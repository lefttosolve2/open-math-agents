import OMAStatements.S_oeis_a092671

/-!
For necessity, split the denominators according to divisibility by the largest
prime power and clear that power from the first sum. For sufficiency, start
with the multiples furnished by the numerator criterion and cancel the
remaining prime powers greater than 6 in descending order. The cancellation
terms sum to at most 5/8, and denominators dividing 60 furnish the final
remainder.

The prime-power denominator argument follows
`Erdos292.erdos_292.variants.prime_pow`. The two-residue pigeonhole argument
is adapted from `Erdos292.erdos_292.variants.martin`.
-/

namespace OMA.A092671Proof

open Finset
open OMA.S_oeis_a092671

private def unitFrac (d : ℕ) : ℚ := 1 / (d : ℚ)

private def total (S : Finset ℕ) : ℚ := ∑ d ∈ S, unitFrac d

private theorem unit_den {d : ℕ} (hd : 0 < d) : (unitFrac d).den = d := by
  simpa [unitFrac, one_div] using Rat.inv_natCast_den_of_pos hd

private theorem unit_num {d : ℕ} (hd : 0 < d) : (unitFrac d).num = 1 := by
  simpa [unitFrac, one_div] using Rat.inv_natCast_num_of_pos hd

private theorem total_nonneg (S : Finset ℕ) : 0 ≤ total S := by
  exact sum_nonneg fun d _ => by unfold unitFrac; positivity

private theorem total_union {S T : Finset ℕ} (h : Disjoint S T) :
    total (S ∪ T) = total S + total T :=
  sum_union h

private theorem total_image_mul (S : Finset ℕ) {q : ℕ} (hq : 0 < q) :
    total (S.image (fun d => q * d)) = total S / q := by
  unfold total
  rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hq h), sum_div]
  apply sum_congr rfl
  intro d hd
  simp only [unitFrac, Nat.cast_mul, div_div, mul_comm]

private theorem den_dvd_of_fraction {r : ℚ} {a : ℤ} {b : ℕ}
    (h : r = (a : ℚ) / b) : r.den ∣ b := by
  rw [h]
  exact Int.ofNat_dvd.mp (by simpa [Rat.divInt_eq_div] using Rat.den_dvd a (b : ℤ))

private theorem num_nondvd {p : ℕ} (hp : p.Prime) {r : ℚ} (h : p ∣ r.den) :
    ¬ (p : ℤ) ∣ r.num := by
  intro hn
  have hh := Nat.dvd_gcd (Int.natCast_dvd.mp hn) h
  rw [r.reduced] at hh
  exact hp.not_dvd_one hh

private def residue (p : ℕ) [Fact p.Prime] (r : ℚ) : ZMod p :=
  (r.num : ZMod p) / (r.den : ZMod p)

private theorem residue_eq {p : ℕ} [Fact p.Prime] {r : ℚ}
    {a : ℤ} {b : ℕ} (hb' : ¬ p ∣ b)
    (h : r = (a : ℚ) / b) : residue p r = (a : ZMod p) / (b : ZMod p) := by
  have hb : (b : ℚ) ≠ 0 := by
    exact_mod_cast (show b ≠ 0 from fun hz => hb' (hz ▸ dvd_zero p))
  have hcross : r.num * (b : ℤ) = a * (r.den : ℤ) := by
    have hh := Rat.mul_den_eq_num r
    nth_rewrite 1 [h] at hh
    apply Int.cast_injective (α := ℚ)
    push_cast
    field_simp [hb] at hh
    linarith
  have hb₀ : (b : ZMod p) ≠ 0 := fun h => hb' ((ZMod.natCast_eq_zero_iff b p).mp h)
  have hd₀ : (r.den : ZMod p) ≠ 0 := fun hz =>
    hb' (dvd_trans ((ZMod.natCast_eq_zero_iff r.den p).mp hz) (den_dvd_of_fraction h))
  have hz := congrArg (fun z : ℤ => (z : ZMod p)) hcross
  push_cast at hz
  exact (div_eq_div_iff hd₀ hb₀).mpr hz

private theorem residue_eq_zero {p : ℕ} [Fact p.Prime] {r : ℚ} (h : ¬ p ∣ r.den) :
    residue p r = 0 ↔ (p : ℤ) ∣ r.num := by
  have hd₀ : (r.den : ZMod p) ≠ 0 := fun hz => h ((ZMod.natCast_eq_zero_iff r.den p).mp hz)
  rw [residue, div_eq_zero_iff, or_iff_left hd₀, ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem num_dvd_iff_of_fraction {p : ℕ} (hp : p.Prime) {r : ℚ}
    {a : ℤ} {b : ℕ} (hb : ¬ p ∣ b)
    (h : r = (a : ℚ) / b) : (p : ℤ) ∣ r.num ↔ (p : ℤ) ∣ a := by
  have : Fact p.Prime := ⟨hp⟩
  have hd : ¬ p ∣ r.den := fun hdiv => hb (hdiv.trans (den_dvd_of_fraction h))
  have hb₀ : (b : ZMod p) ≠ 0 := fun hz => hb ((ZMod.natCast_eq_zero_iff b p).mp hz)
  rw [← residue_eq_zero hd, residue_eq hb h, div_eq_zero_iff, or_iff_left hb₀,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem pow_dvd_lcm_or {p k a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : p ^ k ∣ a.lcm b) : p ^ k ∣ a ∨ p ^ k ∣ b := by
  have hl : a.lcm b ≠ 0 := Nat.lcm_ne_zero ha hb
  rw [hp.pow_dvd_iff_le_factorization hl, Nat.factorization_lcm ha hb, Finsupp.sup_apply,
    le_max_iff] at h
  simpa only [hp.pow_dvd_iff_le_factorization ha, hp.pow_dvd_iff_le_factorization hb] using h

private theorem pow_dvd_total {p k : ℕ} (hp : p.Prime) (hk : 0 < k) {S : Finset ℕ}
    (hS : ∀ d ∈ S, 0 < d) (h : p ^ k ∣ (total S).den) :
    ∃ d ∈ S, p ^ k ∣ d := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [total, sum_empty, Rat.den_zero] at h
      exact False.elim (hp.not_dvd_one ((dvd_pow_self p hk.ne').trans h))
  | @insert d S hnot ih =>
      have hd := hS d (mem_insert_self d S)
      have hdvd := Rat.add_den_dvd_lcm (unitFrac d) (total S)
      have hh := pow_dvd_lcm_or hp (unitFrac d).den_nz (total S).den_nz
        (dvd_trans (by simpa [total, sum_insert hnot] using h) hdvd)
      rcases hh with hh | hh
      · exact ⟨d, mem_insert_self d S, by simpa [unit_den hd] using hh⟩
      · obtain ⟨a, ha, hpa⟩ := ih (fun a ha => hS a (mem_insert_of_mem ha)) hh
        exact ⟨a, mem_insert_of_mem ha, hpa⟩

private theorem pow_dvd_sub_or {p k : ℕ} (hp : p.Prime) {r s : ℚ}
    (h : p ^ k ∣ (r - s).den) : p ^ k ∣ r.den ∨ p ^ k ∣ s.den :=
  pow_dvd_lcm_or hp r.den_nz s.den_nz (h.trans (Rat.sub_den_dvd_lcm r s))

private theorem pow_dvd_mul_cases {p k q j a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : 0 < a) (hn : ¬ q ∣ a) (h : p ^ k ∣ q ^ j * a) :
    (p = q ∧ k ≤ j) ∨ p ^ k ∣ a := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (pow_ne_zero _ hq.ne_zero) ha.ne'),
    Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) ha.ne', Finsupp.add_apply,
    hq.factorization_pow] at h
  by_cases he : p = q
  · subst p
    have hz : a.factorization q = 0 := by
      by_contra hh
      exact hn ((hq.dvd_iff_one_le_factorization ha.ne').mpr (by omega))
    left
    simpa [hz] using h
  · right
    apply (hp.pow_dvd_iff_le_factorization ha.ne').mpr
    simpa [Finsupp.single_eq_of_ne he] using h

private theorem greatest_params {n p e : ℕ} (hn : 1 < n) (hp : p.Prime) (he : 0 < e)
    (hP : IsGreatest {d : ℕ | d ∣ n ∧ IsPrimePow d} (p ^ e)) :
    p ^ e * (n / p ^ e) = n ∧ 0 < n / p ^ e ∧ ¬ p ∣ n / p ^ e := by
  have hmul := Nat.mul_div_cancel' hP.1.1
  refine ⟨hmul, ?_, ?_⟩
  · by_contra! h
    rw [show n / p ^ e = 0 from Nat.eq_zero_of_le_zero h, mul_zero] at hmul
    omega
  · intro hm
    have h : p ^ (e + 1) ∣ n := by
      rw [← hmul, pow_succ]
      exact mul_dvd_mul_left _ hm
    have := hP.2 (show p ^ (e + 1) ∈ {d : ℕ | d ∣ n ∧ IsPrimePow d} from
      ⟨h, (isPrimePow_nat_iff _).mpr ⟨p, e + 1, hp, by omega, rfl⟩⟩)
    exact (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)).not_ge this

private theorem forward {n p e : ℕ} (hp : p.Prime) (he : 0 < e) (hdiv : p ^ e ∣ n)
    (h : InA092671 n) :
    ∃ T ⊆ Ico 1 (n / p ^ e), (p : ℤ) ∣ (unitFrac (n / p ^ e) + total T).num := by
  classical
  obtain ⟨S, hS, hSn, hsum⟩ := h
  change total S = 1 at hsum
  set P := p ^ e
  set m := n / P
  have hP : 0 < P := pow_pos hp.pos _
  have hn : P * m = n := Nat.mul_div_cancel' hdiv
  let A := S.filter (fun d => P ∣ d)
  let B := S.filter (fun d => ¬ P ∣ d)
  let U := A.image (fun d => d / P)
  have hmU : m ∈ U := mem_image.mpr ⟨n, mem_filter.mpr ⟨hSn, hdiv⟩, rfl⟩
  have hU : U ⊆ Icc 1 m := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    obtain ⟨hdS, hdP⟩ := mem_filter.mp hd
    have hd' := mem_Icc.mp (hS hdS)
    refine mem_Icc.mpr ⟨?_, Nat.div_le_div_right hd'.2⟩
    have hm := Nat.mul_div_cancel' hdP
    by_contra! hzero
    rw [show d / P = 0 from Nat.lt_one_iff.mp hzero, mul_zero] at hm
    omega
  have hA : U.image (fun d => P * d) = A := by
    ext d
    constructor
    · intro hd
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      rwa [Nat.mul_div_cancel' (mem_filter.mp hy).2]
    · intro hd
      exact mem_image.mpr ⟨d / P, mem_image_of_mem _ hd,
        Nat.mul_div_cancel' (mem_filter.mp hd).2⟩
  let r := 1 - total B
  have hUeq : total U = (P : ℚ) * r := by
    have hsplit := sum_filter_add_sum_filter_not S (fun d => P ∣ d) unitFrac
    change total A + total B = total S at hsplit
    rw [hsum, ← hA, total_image_mul _ hP] at hsplit
    have hP0 : (P : ℚ) ≠ 0 := by positivity
    dsimp [r]
    field_simp at hsplit
    linarith
  have hr : ¬ P ∣ r.den := by
    intro hh
    rcases pow_dvd_sub_or hp hh with hh | hh
    · exact hp.not_dvd_one ((dvd_pow_self p he.ne').trans (by simpa using hh))
    · obtain ⟨d, hd, hpd⟩ := pow_dvd_total hp he
        (fun d hd => (mem_Icc.mp (hS (mem_filter.mp hd).1)).1) hh
      exact (mem_filter.mp hd).2 hpd
  set k := r.den.factorization p
  let b := r.den / p ^ k
  have hb : 0 < b := Nat.ordCompl_pos p r.den_nz
  have hb' : ¬ p ∣ b := Nat.not_dvd_ordCompl hp r.den_nz
  have hk : k < e := by
    by_contra hh
    exact hr ((hp.pow_dvd_iff_le_factorization r.den_nz).mpr (by omega))
  have hr_eq : r = (r.num : ℚ) / (((p ^ k * b : ℕ)) : ℚ) := by
    rw [Nat.ordProj_mul_ordCompl_eq_self r.den p]
    exact (Rat.num_div_den r).symm
  have hcrit : (p : ℤ) ∣ (total U).num := by
    refine (num_dvd_iff_of_fraction hp hb' (a := (p : ℤ) ^ (e - k) * r.num) ?_).2 ?_
    · have hpow : p ^ e = p ^ (e - k) * p ^ k := by rw [← pow_add]; congr 1; omega
      rw [hUeq, show P = p ^ e from rfl, hpow]
      nth_rewrite 1 [hr_eq]
      push_cast
      have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp [hpq]
    · exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  refine ⟨U.erase m, ?_, ?_⟩
  · intro d hd
    obtain ⟨hne, hdu⟩ := mem_erase.mp hd
    obtain ⟨hd₁, hd₂⟩ := mem_Icc.mp (hU hdu)
    exact mem_Ico.mpr ⟨hd₁, lt_of_le_of_ne hd₂ hne⟩
  · have hsplit : total U = unitFrac m + total (U.erase m) := by
      rw [add_comm]; exact (sum_erase_add U unitFrac hmU).symm
    rwa [hsplit] at hcrit

private theorem den_nondvd_add {p : ℕ} (hp : p.Prime) {r s : ℚ}
    (hr : ¬ p ∣ r.den) (hs : ¬ p ∣ s.den) : ¬ p ∣ (r + s).den := by
  intro h
  exact (hp.dvd_mul.mp (h.trans (Rat.add_den_dvd _ _))).elim hr hs

private theorem den_nondvd_sub {p : ℕ} (hp : p.Prime) {r s : ℚ}
    (hr : ¬ p ∣ r.den) (hs : ¬ p ∣ s.den) : ¬ p ∣ (r - s).den := by
  intro h
  exact (hp.dvd_mul.mp (h.trans (Rat.sub_den_dvd _ _))).elim hr hs

private theorem residue_add {p : ℕ} [Fact p.Prime] {r s : ℚ}
    (hr : ¬ p ∣ r.den) (hs : ¬ p ∣ s.den) : residue p (r + s) = residue p r + residue p s := by
  have hp := (Fact.out : p.Prime)
  have heq : r + s = ((r.num * s.den + s.num * r.den : ℤ) : ℚ) / (r.den * s.den : ℕ) := by
    conv_lhs => rw [← r.num_div_den, ← s.num_div_den]
    push_cast
    field_simp
  rw [residue_eq (hp.prime.not_dvd_mul hr hs) heq]
  unfold residue
  push_cast
  have hr₀ : (r.den : ZMod p) ≠ 0 := fun hz => hr ((ZMod.natCast_eq_zero_iff r.den p).mp hz)
  have hs₀ : (s.den : ZMod p) ≠ 0 := fun hz => hs ((ZMod.natCast_eq_zero_iff s.den p).mp hz)
  field_simp

private theorem residue_sub {p : ℕ} [Fact p.Prime] {r s : ℚ}
    (hr : ¬ p ∣ r.den) (hs : ¬ p ∣ s.den) : residue p (r - s) = residue p r - residue p s := by
  rw [sub_eq_add_neg, residue_add hr (by simpa using hs)]
  simp [residue, sub_eq_add_neg, neg_div]

private theorem residue_total {p : ℕ} [Fact p.Prime] {K : Finset ℕ}
    (hK : ∀ t ∈ K, ¬ p ∣ t) :
    ¬ p ∣ (total K).den ∧ residue p (total K) = ∑ t ∈ K, (t : ZMod p)⁻¹ := by
  classical
  have hp := (Fact.out : p.Prime)
  induction K using Finset.induction_on with
  | empty => simp [total, residue, hp.not_dvd_one]
  | @insert t K ht ih =>
      have ht' := hK t (mem_insert_self _ _)
      have ht₀ : 0 < t := Nat.pos_of_ne_zero (fun hz => ht' (hz ▸ dvd_zero p))
      have htden : ¬ p ∣ (unitFrac t).den := by simpa [unit_den ht₀] using ht'
      obtain ⟨hden, hz⟩ := ih (fun u hu => hK u (mem_insert_of_mem hu))
      have heq : total (insert t K) = unitFrac t + total K := sum_insert ht
      rw [heq, sum_insert ht, residue_add htden hden, hz]
      refine ⟨den_nondvd_add hp htden hden, ?_⟩
      simp [residue, unit_num ht₀, unit_den ht₀, one_div]

private theorem den_div_pow_dvd {p k : ℕ} (hp : p.Prime) (hk : 0 < k) {r : ℚ}
    (hnum : (p : ℤ) ∣ r.num) :
    (r / ((p ^ k : ℕ) : ℚ)).den ∣ p ^ (k - 1) * r.den := by
  obtain ⟨a, ha⟩ := hnum
  have hpw : p ^ k = p ^ (k - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hk]
  apply den_dvd_of_fraction (a := a)
  conv_lhs => rw [← r.num_div_den, ha, hpw]
  push_cast
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpow : (p : ℚ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hpq
  have hden : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  field_simp

/-- All prime-power divisors of a denominator are at most the cutoff. -/
private def Bounded (b d : ℕ) : Prop :=
  ∀ l k : ℕ, l.Prime → 0 < k → l ^ k ∣ d → l ^ k ≤ b

/-- Prime powers above the square-root cutoff must be powers of the original prime. -/
private def Admissible (n p d : ℕ) : Prop :=
  ∀ l k : ℕ, l.Prime → 0 < k → l ^ k ∣ d → (l ^ k) ^ 2 ≤ n ∨ l = p

private theorem bounded_mono {a b d : ℕ} (h : a ≤ b) (hd : Bounded a d) : Bounded b d :=
  fun l k hl hk hdiv => (hd l k hl hk hdiv).trans h

private theorem pow_cofactor {r : ℚ} {l k : ℕ} (hl : l.Prime) (hk : 0 < k)
    (hr : Bounded (l ^ k) r.den) (hd : l ^ k ∣ r.den) :
    0 < r.den / l ^ k ∧ ¬ l ∣ r.den / l ^ k := by
  have hfac := Nat.mul_div_cancel' hd
  refine ⟨?_, ?_⟩
  · by_contra! h
    rw [show r.den / l ^ k = 0 from Nat.eq_zero_of_le_zero h, mul_zero] at hfac
    exact r.den_nz hfac.symm
  · intro h
    have hpow : l ^ (k+1) ∣ r.den := by
      rw [← hfac, pow_succ]
      exact mul_dvd_mul_left _ h
    exact (Nat.pow_lt_pow_right hl.one_lt (Nat.lt_succ_self k)).not_ge
      (hr l (k+1) hl (by omega) hpow)

private theorem correction {n p l k : ℕ} (hl : l.Prime) (hk : 0 < k) [Fact l.Prime]
    {r : ℚ} (hr : Bounded (l ^ k) r.den) (ha : Admissible n p r.den) (hdiv : l ^ k ∣ r.den)
    {K : Finset ℕ}
    (hK : ∀ t ∈ K, t < l ^ k ∧ ¬ l ∣ t ∧ t ^ 2 ≤ n)
    (hz : ∑ t ∈ K, (t : ZMod l)⁻¹ = (r.num : ZMod l) / (r.den / l ^ k : ℕ)) :
    let S := K.image (fun t => l ^ k * t)
    ¬ l ^ k ∣ (r - total S).den ∧ Bounded (l ^ k) (r - total S).den ∧
      Admissible n p (r - total S).den ∧ ∀ d ∈ S, Bounded (l ^ k) d := by
  set q := l ^ k
  have hq : 0 < q := pow_pos hl.pos _
  have hq₀ : (q : ℚ) ≠ 0 := by positivity
  obtain ⟨hb, hb'⟩ := pow_cofactor hl hk hr hdiv
  let S := K.image (fun t => q * t)
  let u := (q : ℚ) * r
  have hu : u = (r.num : ℚ) / (r.den / q : ℕ) := by
    have hcast : ((q : ℚ) * (r.den / q : ℕ)) = (r.den : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' hdiv
    dsimp [u]
    conv_lhs => rw [← r.num_div_den]
    rw [← hcast]
    have hb₀ : ((r.den / q : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
  have hdu : ¬ l ∣ u.den := fun h => hb' (h.trans (den_dvd_of_fraction hu))
  obtain ⟨hdK, hzK⟩ := residue_total (fun t ht => (hK t ht).2.1)
  have huv : (l : ℤ) ∣ (u - total K).num := by
    apply (residue_eq_zero (den_nondvd_sub hl hdu hdK)).mp
    rw [residue_sub hdu hdK, residue_eq hb' hu, hzK, hz, sub_self]
  have hdivide : r - total S = (u - total K) / (q : ℚ) := by
    rw [show total S = total K / q from total_image_mul _ hq, sub_div]
    simp [u, hq₀, mul_comm (q : ℚ) r]
  have hndvd : ¬ q ∣ (r - total S).den := by
    rw [hdivide]
    intro h
    have hv := h.trans (den_div_pow_dvd hl hk huv)
    have hqeq : q = l ^ (k - 1) * l := by dsimp [q]; rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [hqeq] at hv
    exact den_nondvd_sub hl hdu hdK ((mul_dvd_mul_iff_left (pow_pos hl.pos _).ne').mp hv)
  have hcases : ∀ d ∈ S, ∀ a j, a.Prime → a ^ j ∣ d →
      (a = l ∧ j ≤ k) ∨ ∃ t ∈ K, a ^ j ∣ t := by
    intro d hd a j hap haj
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
    have ht₀ : 0 < t := Nat.pos_of_ne_zero (fun hz => (hK t ht).2.1 (hz ▸ dvd_zero l))
    exact (pow_dvd_mul_cases hap hl ht₀ (hK t ht).2.1 haj).imp id (fun h => ⟨t, ht, h⟩)
  have hSpos : ∀ d ∈ S, 0 < d := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
    exact Nat.mul_pos hq (Nat.pos_of_ne_zero (fun hz : t = 0 => (hK t ht).2.1 (hz ▸ dvd_zero l)))
  have hBd : ∀ d ∈ S, Bounded q d := by
    intro d hd a j hap hj haj
    rcases hcases d hd a j hap haj with ⟨rfl, hjk⟩ | ⟨t, ht, htdiv⟩
    · exact Nat.pow_le_pow_right hl.pos hjk
    · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (fun hz : t = 0 => (hK t ht).2.1 (hz ▸ dvd_zero l)))
        htdiv).trans (hK t ht).1.le
  refine ⟨hndvd, ?_, ?_, hBd⟩
  · intro a j hap hj haj
    rcases pow_dvd_sub_or hap haj with h | h
    · exact hr a j hap hj h
    · obtain ⟨d, hd, hdd⟩ := pow_dvd_total hap hj hSpos h
      exact hBd d hd a j hap hj hdd
  · intro a j hap hj haj
    rcases pow_dvd_sub_or hap haj with h | h
    · exact ha a j hap hj h
    · obtain ⟨d, hd, hdd⟩ := pow_dvd_total hap hj hSpos h
      rcases hcases d hd a j hap hdd with ⟨he, hjk⟩ | ⟨t, ht, htdiv⟩
      · subst a
        rcases ha l k hl hk hdiv with h | h
        · exact Or.inl (le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right hl.pos hjk) 2) h)
        · exact Or.inr h
      · have ht₀ : 0 < t := Nat.pos_of_ne_zero (fun hz => (hK t ht).2.1 (hz ▸ dvd_zero l))
        exact Or.inl (le_trans (Nat.pow_le_pow_left (Nat.le_of_dvd ht₀ htdiv) 2) (hK t ht).2.2)

private theorem unit_nonneg (d : ℕ) : 0 ≤ unitFrac d := by
  unfold unitFrac
  positivity

private theorem unit_antitone {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    unitFrac b ≤ unitFrac a :=
  one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast hab)

/-- Telescoping cost for the odd prime powers at most the square-root cutoff. -/
private def oddBudget (b : ℕ) : ℚ :=
  1/2 - unitFrac (max 2 ((b - 1) / 2))

/-- The sum of `c / l ^ j` over powers with `k < j` and `l ^ j ≤ b`. -/
private def powerBudget (l k : ℕ) (c : ℚ) (b : ℕ) : ℚ :=
  c * (unitFrac ((l - 1) * l ^ k) -
    unitFrac ((l - 1) * l ^ max k (Nat.log l b)))

private def budget (p b : ℕ) : ℚ :=
  oddBudget b + powerBudget 2 2 (1/3) b +
    if 2 < p then powerBudget p 1 (1/4) b else 0

private theorem oddBudget_mono : Monotone oddBudget := by
  intro a b hab
  unfold oddBudget
  exact sub_le_sub_left (unit_antitone (by omega)
    (max_le_max_left _ (Nat.div_le_div_right (Nat.sub_le_sub_right hab 1)))) _

private theorem powerBudget_mono {l k : ℕ} (hl : 1 < l) {c : ℚ} (hc : 0 ≤ c) :
    Monotone (powerBudget l k c) := by
  intro a b hab
  unfold powerBudget
  apply mul_le_mul_of_nonneg_left _ hc
  apply sub_le_sub_left
  apply unit_antitone (Nat.mul_pos (by omega) (pow_pos (by omega) _))
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
    (max_le_max_left _ (Nat.log_mono_right hab)))

private theorem budget_mono (p : ℕ) : Monotone (budget p) := by
  intro a b h
  unfold budget
  gcongr
  · exact oddBudget_mono h
  · exact powerBudget_mono (by decide : 1 < 2) (by norm_num : (0 : ℚ) ≤ 1/3) h
  · split_ifs with hp
    · exact powerBudget_mono (by omega : 1 < p) (by norm_num : (0 : ℚ) ≤ 1/4) h
    · rfl

private theorem budget_nonneg (p b : ℕ) : 0 ≤ budget p b := by
  have h := budget_mono p (Nat.zero_le b)
  have h0 : budget p 0 = 0 := by
    unfold budget oddBudget powerBudget
    simp [Nat.log_zero_right]
    norm_num [unitFrac]
  simpa only [h0] using h

private theorem budget_le (p b : ℕ) : budget p b ≤ 5/8 := by
  have ho : oddBudget b ≤ 1/2 := sub_le_self _ (unit_nonneg _)
  have he : powerBudget 2 2 (1/3) b ≤ 1/12 := by
    unfold powerBudget
    calc
      _ ≤ (1/3 : ℚ) * unitFrac 4 :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (unit_nonneg _)) (by norm_num)
      _ = 1/12 := by norm_num [unitFrac]
  unfold budget
  split_ifs with hp
  · have h3 := unit_antitone (by decide : 0 < 6)
      (show 6 ≤ (p - 1) * p ^ 1 by
        rw [pow_one]
        exact Nat.mul_le_mul (show 2 ≤ p - 1 by omega) (show 3 ≤ p by omega))
    have hx : powerBudget p 1 (1/4) b ≤ 1/24 := by
      unfold powerBudget
      calc
        _ ≤ (1/4 : ℚ) * unitFrac 6 :=
          mul_le_mul_of_nonneg_left ((sub_le_self _ (unit_nonneg _)).trans h3) (by norm_num)
        _ = 1/24 := by norm_num [unitFrac]
    linarith
  · linarith

private theorem oddBudget_step {q : ℕ} (hq : 7 ≤ q) (hodd : q % 2 = 1) :
    oddBudget q - oddBudget (q - 1) =
      unitFrac ((q - 3) / 2) - unitFrac (((q - 3) / 2) + 1) := by
  have h1 : max 2 ((q - 1) / 2) = (q - 3) / 2 + 1 := by omega
  have h2 : max 2 ((q - 1 - 1) / 2) = (q - 3) / 2 := by omega
  unfold oddBudget
  rw [h1, h2]
  ring

private theorem powerBudget_step {l j k : ℕ} (hl : 1 < l) (hkj : k < j) (c : ℚ) :
    powerBudget l k c (l ^ j) - powerBudget l k c (l ^ j - 1) = c * unitFrac (l ^ j) := by
  have hj : 0 < j := by omega
  have hpow : l ^ (j - 1) < l ^ j := Nat.pow_lt_pow_right hl (by omega)
  have hprev : Nat.log l (l ^ j - 1) = j - 1 := by
    have hpos : 0 < l ^ (j - 1) := pow_pos (by omega) _
    have hlow := Nat.le_log_of_pow_le hl (show l ^ (j - 1) ≤ l ^ j - 1 by omega)
    have hhigh := Nat.log_lt_of_lt_pow (b := l) (x := j)
      (show l ^ j - 1 ≠ 0 by omega) (show l ^ j - 1 < l ^ j by omega)
    omega
  unfold powerBudget unitFrac
  rw [Nat.log_pow hl, hprev, max_eq_right hkj.le, max_eq_right (by omega : k ≤ j - 1)]
  have hpowQ : (l : ℚ) ^ j = (l : ℚ) ^ (j - 1) * l := by
    rw [← pow_succ, Nat.sub_add_cancel hj]
  have hlQ : (1 : ℚ) < l := by exact_mod_cast hl
  have hlQ' : (l : ℚ) ≠ 0 := by positivity
  have hsub : (l : ℚ) - 1 ≠ 0 := by linarith
  push_cast [Nat.cast_sub (show 1 ≤ l by omega)]
  rw [hpowQ]
  field_simp
  ring

private theorem budget_step_odd {p q : ℕ} (hq : 7 ≤ q) (hodd : q % 2 = 1) :
    (2 : ℚ) * unitFrac (q * ((q - 3) / 2)) ≤ budget p q - budget p (q - 1) := by
  set d := (q - 3) / 2
  have hd : 0 < d := by omega
  have hq' : 2 * (d + 1) ≤ q := by omega
  have hpd : (2 : ℚ) * (d + 1) ≤ q := by exact_mod_cast hq'
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
  have hqQ : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  have h0 : (2 : ℚ) * unitFrac (q * d) ≤ unitFrac d - unitFrac (d + 1) := by
    unfold unitFrac
    push_cast
    rw [show (1 : ℚ) / d - 1 / (d + 1) = 1 / (d * (d + 1)) by field_simp; ring]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hpd hdQ.le]
  have h1 := powerBudget_mono (k := 2) (by decide : 1 < 2) (by norm_num : (0 : ℚ) ≤ 1/3)
    (Nat.sub_le q 1)
  have h2 := oddBudget_step hq hodd
  unfold budget
  split_ifs with hp
  · have h3 := powerBudget_mono (k := 1) (by omega : 1 < p) (by norm_num : (0 : ℚ) ≤ 1/4)
      (Nat.sub_le q 1)
    linarith
  · linarith

private theorem budget_step_even {p j : ℕ} (hj : 2 < j) :
    (1/3 : ℚ) * unitFrac (2 ^ j) ≤ budget p (2 ^ j) - budget p (2 ^ j - 1) := by
  have h1 := powerBudget_step (by decide : 1 < 2) hj (1/3)
  have h2 := oddBudget_mono (Nat.sub_le (2 ^ j) 1)
  unfold budget
  split_ifs with hp
  · have h3 := powerBudget_mono (k := 1) (by omega : 1 < p) (by norm_num : (0 : ℚ) ≤ 1/4)
      (Nat.sub_le (2 ^ j) 1)
    linarith
  · linarith

private theorem budget_step_exception {p j : ℕ} (hp : 2 < p) (hj : 1 < j) :
    (1/4 : ℚ) * unitFrac (p ^ j) ≤ budget p (p ^ j) - budget p (p ^ j - 1) := by
  have h1 := powerBudget_step (by omega : 1 < p) hj (1/4)
  have h2 := oddBudget_mono (Nat.sub_le (p ^ j) 1)
  have h3 := powerBudget_mono (k := 2) (by decide : 1 < 2) (by norm_num : (0 : ℚ) ≤ 1/3)
    (Nat.sub_le (p ^ j) 1)
  unfold budget
  rw [if_pos hp, if_pos hp]
  linarith

/-- The inverses of the upper half of the nonzero residues contain two distinct
elements summing to any prescribed residue. -/
private theorem two_inverse {l : ℕ} (hl : l.Prime) (hl7 : 7 ≤ l) [Fact l.Prime]
    (z : ZMod l) :
    ∃ a b : ℕ, (l - 3) / 2 ≤ a ∧ (l - 3) / 2 ≤ b ∧ a < l ∧ b < l ∧
      a ≠ b ∧ (a : ZMod l)⁻¹ + (b : ZMod l)⁻¹ = z := by
  classical
  have : NeZero l := ⟨hl.ne_zero⟩
  let I := Ico ((l - 3) / 2) l
  let f := fun t : ℕ => (t : ZMod l)⁻¹
  let A := I.image f
  let B := I.image (fun t => z - f t)
  have hI : I.card = l - (l - 3) / 2 := by simp [I]
  have hinj : Set.InjOn f (I : Set ℕ) := by
    intro a ha b hb hab
    have h := congrArg ZMod.val (inv_injective hab)
    change ((a : ZMod l).val) = ((b : ZMod l).val) at h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_Ico.mp ha).2,
      Nat.mod_eq_of_lt (mem_Ico.mp hb).2] at h
    exact h
  have hA : A.card = I.card := card_image_of_injOn hinj
  have hB : B.card = I.card := card_image_of_injOn
    (fun _ ha _ hb hab => hinj ha hb (sub_right_injective hab))
  have hU : (A ∪ B).card ≤ l := by
    simpa [ZMod.card] using card_le_card (subset_univ (A ∪ B))
  have hcard := card_union_add_card_inter A B
  have hErase := pred_card_le_card_erase (s := A ∩ B) (a := z / (2 : ZMod l))
  have hpos : 0 < ((A ∩ B).erase (z / (2 : ZMod l))).card := by omega
  obtain ⟨x, hx⟩ := card_pos.mp hpos
  obtain ⟨hxne, hx⟩ := mem_erase.mp hx
  obtain ⟨hxA, hxB⟩ := mem_inter.mp hx
  obtain ⟨a, ha, heqa⟩ := mem_image.mp hxA
  obtain ⟨b, hb, heqb⟩ := mem_image.mp hxB
  have hzsum : f a + f b = z := by rw [heqa, ← heqb]; ring
  have hne : a ≠ b := by
    rintro rfl
    have htwo : (2 : ZMod l) ≠ 0 := by
      exact_mod_cast (show ((2 : ℕ) : ZMod l) ≠ 0 from fun hz =>
        (show ¬ l ∣ 2 from fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega)
          ((ZMod.natCast_eq_zero_iff 2 l).mp hz))
    apply hxne
    rw [← heqa, eq_div_iff htwo]
    linear_combination hzsum
  exact ⟨a, b, (mem_Ico.mp ha).1, (mem_Ico.mp hb).1, (mem_Ico.mp ha).2,
    (mem_Ico.mp hb).2, hne, hzsum⟩

private theorem inv_val {l : ℕ} (hl : l.Prime) [Fact l.Prime] {z : ZMod l} (hz : z ≠ 0) :
    ∃ a : ℕ, 0 < a ∧ a < l ∧ (a : ZMod l) = z⁻¹ := by
  have : NeZero l := ⟨hl.ne_zero⟩
  refine ⟨z⁻¹.val, ?_, ZMod.val_lt _, ZMod.natCast_zmod_val _⟩
  apply Nat.pos_of_ne_zero
  intro h
  exact (inv_ne_zero hz) (by rw [← ZMod.natCast_zmod_val z⁻¹, h, Nat.cast_zero])

private theorem unit_mul (a b : ℕ) : unitFrac (a * b) = unitFrac a * unitFrac b := by
  simp [unitFrac, Nat.cast_mul, one_div, mul_comm]

private theorem choose_terms {n p e m l k : ℕ} (hl : l.Prime) (hk : 0 < k) [Fact l.Prime]
    (hm : 2 ≤ m) (hn : p ^ e * m = n) (hqP : l ^ k < p ^ e) (hq7 : 7 ≤ l ^ k)
    (had : (l ^ k) ^ 2 ≤ n ∨ l = p) {z : ZMod l} (hz : z ≠ 0) :
    ∃ K : Finset ℕ,
      (∀ t ∈ K, t < l ^ k ∧ ¬ l ∣ t ∧ t ^ 2 ≤ n ∧ l ^ k * t < n) ∧
      (∑ t ∈ K, (t : ZMod l)⁻¹) = z ∧
      total (K.image (fun t => l ^ k * t)) ≤ budget p (l ^ k) - budget p (l ^ k - 1) := by
  classical
  set q := l ^ k
  have hq : 0 < q := by omega
  have hlq : l ≤ q := Nat.le_self_pow hk.ne' _
  obtain ⟨a, ha, halt, hac⟩ := inv_val hl hz
  have singleton : ∀ t : ℕ, t < q → t ^ 2 ≤ n → q * t < n → (t : ZMod l) = z⁻¹ →
      unitFrac (q * t) ≤ budget p q - budget p (q - 1) →
      ∃ K : Finset ℕ,
        (∀ t ∈ K, t < q ∧ ¬ l ∣ t ∧ t ^ 2 ≤ n ∧ q * t < n) ∧
        (∑ t ∈ K, (t : ZMod l)⁻¹) = z ∧
        total (K.image (fun t => q * t)) ≤ budget p q - budget p (q - 1) := by
    intro t ht ht2 htn htz hcost
    refine ⟨{t}, ?_, by simp [htz], by simpa [total] using hcost⟩
    intro u hu
    rw [mem_singleton.mp hu]
    refine ⟨ht, ?_, ht2, htn⟩
    intro h
    exact inv_ne_zero hz (htz.symm.trans ((ZMod.natCast_eq_zero_iff t l).mpr h))
  have evenCost : ∀ t : ℕ, 3 ≤ t → l = 2 →
      unitFrac (q * t) ≤ budget p q - budget p (q - 1) := by
    intro t ht htwo
    subst l
    have hk' : 2 < k := by
      by_contra! h
      have hh := Nat.pow_le_pow_right (by decide : 0 < 2) h
      change 7 ≤ 2 ^ k at hq7
      omega
    rw [unit_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_right (unit_antitone (by decide : 0 < 3) ht)
      (unit_nonneg q)).trans (budget_step_even hk')
  by_cases hregular : q ^ 2 ≤ n
  · have htn : ∀ t < q, t ^ 2 ≤ n ∧ q * t < n := by
      intro t ht
      exact ⟨(Nat.pow_le_pow_left ht.le 2).trans hregular,
        (Nat.mul_lt_mul_of_pos_left ht hq).trans_le (by simpa [pow_two] using hregular)⟩
    by_cases hek : k = 1
    · have hqe : q = l := by simp [q, hek]
      obtain ⟨a, b, ha₁, hb₁, ha₂, hb₂, hne, hsum⟩ := two_inverse hl (by omega) z
      have haQ : a < q := by omega
      have hbQ : b < q := by omega
      have hqa : 0 < q * ((q - 3) / 2) := Nat.mul_pos hq (by omega)
      have hdvd : ∀ t < l, 0 < t → ¬ l ∣ t := fun t ht ht' h => ht.not_ge (Nat.le_of_dvd ht' h)
      have hodd : q % 2 = 1 := by
        rcases hl.eq_two_or_odd with h | h <;> omega
      have hinj : q * a ≠ q * b := fun h => hne (Nat.eq_of_mul_eq_mul_left hq h)
      refine ⟨{a,b}, ?_, by simpa [sum_pair hne] using hsum, ?_⟩
      · intro t ht
        rcases mem_insert.mp ht with rfl | ht
        · exact ⟨haQ, hdvd _ ha₂ (by omega), htn _ haQ⟩
        · rw [mem_singleton.mp ht]
          exact ⟨hbQ, hdvd _ hb₂ (by omega), htn _ hbQ⟩
      · have ha' := unit_antitone hqa (Nat.mul_le_mul_left q (show (q - 3) / 2 ≤ a by omega))
        have hb' := unit_antitone hqa (Nat.mul_le_mul_left q (show (q - 3) / 2 ≤ b by omega))
        have hpair := budget_step_odd (p := p) hq7 hodd
        simp only [image_insert, image_singleton, total, sum_pair hinj]
        linarith
    · have hk2 : 2 ≤ k := by omega
      have hll : l * l ≤ q := by
        rw [← pow_two]
        exact Nat.pow_le_pow_right hl.pos hk2
      have h2l : 2 * l ≤ q := (Nat.mul_le_mul_right l hl.two_le).trans hll
      let t := q - l + a
      have htq : t < q := by omega
      have htz : (t : ZMod l) = z⁻¹ := by
        dsimp [t]
        rw [Nat.cast_add, Nat.cast_sub hlq, Nat.cast_pow, ZMod.natCast_self,
          zero_pow hk.ne', sub_zero, zero_add, hac]
      obtain ⟨ht2, htN⟩ := htn t htq
      apply singleton t htq ht2 htN htz
      rcases hl.eq_two_or_odd with htwo | hodd
      · exact evenCost t (by omega) htwo
      · have hoddq : q % 2 = 1 :=
          Nat.odd_iff.mp ((Nat.odd_iff.mpr hodd).pow)
        have h₀ : 0 < q * ((q - 3) / 2) := Nat.mul_pos hq (by omega)
        have h₁ := unit_antitone h₀ (Nat.mul_le_mul_left q (show (q - 3) / 2 ≤ t by omega))
        have h₂ := budget_step_odd (p := p) hq7 hoddq
        linarith [unit_nonneg (q * ((q - 3) / 2))]
  · have hlp : l = p := had.resolve_left hregular
    subst p
    have hkE : k < e := by
      by_contra! h
      exact hqP.not_ge (Nat.pow_le_pow_right hl.pos h)
    have hqL : q * l ≤ l ^ e := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right hl.pos (by omega)
    have hP2 : 2 * l ^ e ≤ n := by
      rw [← hn, mul_comm 2]
      exact Nat.mul_le_mul_left _ hm
    have hk2 : 2 ≤ k := by
      by_contra! h
      have h1 : k = 1 := by omega
      have he2 : 2 ≤ e := by omega
      apply hregular
      simp only [q, h1, pow_one]
      exact (Nat.pow_le_pow_right hl.pos he2).trans
        ((Nat.le_mul_of_pos_right _ (by omega : 0 < m)).trans_eq hn)
    have hll : l * l ≤ q := by
      rw [← pow_two]
      exact Nat.pow_le_pow_right hl.pos hk2
    have h2l : 2 * l ≤ q := (Nat.mul_le_mul_right l hl.two_le).trans hll
    let t := l + a
    have htq : t < q := by omega
    have htz : (t : ZMod l) = z⁻¹ := by
      simp [t, hac]
    have htN : q * t < n := by
      calc
        q * t < q * (2 * l) := Nat.mul_lt_mul_of_pos_left (by omega) hq
        _ = 2 * (q * l) := by ring
        _ ≤ 2 * l ^ e := Nat.mul_le_mul_left _ hqL
        _ ≤ n := hP2
    have ht2 : t ^ 2 ≤ n := by
      rw [pow_two]
      exact (Nat.mul_le_mul_right t htq.le).trans htN.le
    apply singleton t htq ht2 htN htz
    rcases eq_or_lt_of_le hl.two_le with htwo | hl3
    · exact evenCost t (by omega) htwo.symm
    · rw [unit_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_right (unit_antitone (by decide : 0 < 4)
        (show 4 ≤ t by omega)) (unit_nonneg q)).trans (budget_step_exception hl3 (by omega))

private theorem lcmUpto_sixty : Nat.lcmUpto 6 = 60 := by decide

private theorem bounded_sixty : Bounded 6 60 := by
  intro l k hl hk hd
  rw [← lcmUpto_sixty] at hd
  have h := (hl.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero 6)).mp hd
  rw [Nat.factorization_lcmUpto _ hl] at h
  exact (Nat.pow_le_pow_right hl.pos h).trans (Nat.pow_log_le_self _ (by decide))

private theorem dvd_sixty {d : ℕ} (h : Bounded 6 d) : d ∣ 60 := by
  rw [← lcmUpto_sixty, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro l k hl hk
  by_cases hk0 : k = 0
  · simp [hk0]
  have hle := h l k hl (Nat.pos_of_ne_zero hk0) hk
  exact dvd_lcm (f := id) (mem_Icc.mpr
    ⟨Nat.one_le_pow _ _ hl.pos, hle⟩)

/-- Cancel the large prime powers in descending order. Each correction term
has the current prime power as its largest one, so different steps are disjoint. -/
private theorem remove_large {n p e m : ℕ} (hm : 2 ≤ m) (hn : p ^ e * m = n)
    (b : ℕ) (hb : b < p ^ e) (r : ℚ) (hr : Bounded b r.den)
    (had : Admissible n p r.den) :
    ∃ S : Finset ℕ, (∀ d ∈ S, 0 < d ∧ d < n ∧ Bounded b d ∧ ¬ d ∣ 60) ∧
      total S ≤ budget p b ∧ Bounded 6 (r - total S).den := by
  classical
  induction b using Nat.strong_induction_on generalizing r with
  | h b ih =>
    by_cases h6 : b ≤ 6
    · exact ⟨∅, by simp, by simpa [total] using budget_nonneg p b,
        by simpa [total] using bounded_mono h6 hr⟩
    have hprev : b - 1 < b := by omega
    by_cases hlow : Bounded (b - 1) r.den
    · obtain ⟨S, hS, hcost, hden⟩ := ih (b - 1) hprev (hprev.trans hb) r hlow had
      exact ⟨S, fun d hd => by
        obtain ⟨h0, hn, hBd, h60⟩ := hS d hd
        exact ⟨h0, hn, bounded_mono hprev.le hBd, h60⟩,
        hcost.trans (budget_mono p hprev.le), hden⟩
    unfold Bounded at hlow
    push Not at hlow
    obtain ⟨l, k, hl, hk, hdiv, hge⟩ := hlow
    have heq : l ^ k = b := by have := hr l k hl hk hdiv; omega
    subst b
    have : Fact l.Prime := ⟨hl⟩
    let z : ZMod l := (r.num : ZMod l) / (r.den / l ^ k : ℕ)
    have hqpos : 0 < l ^ k := pow_pos hl.pos _
    have hz : z ≠ 0 := by
      apply div_ne_zero
      · intro hh
        exact num_nondvd hl ((dvd_pow_self l hk.ne').trans hdiv)
          ((ZMod.intCast_zmod_eq_zero_iff_dvd r.num l).mp hh)
      · intro hh
        exact (pow_cofactor hl hk hr hdiv).2 ((ZMod.natCast_eq_zero_iff _ l).mp hh)
    obtain ⟨K, hK, hsum, hcost⟩ := choose_terms hl hk hm hn hb (by omega)
      (had l k hl hk hdiv) hz
    let C := K.image (fun t => l ^ k * t)
    have hCdiv : ∀ d ∈ C, l ^ k ∣ d := by
      intro d hd
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
      exact dvd_mul_right _ _
    obtain ⟨hnot, hbound, had', hCB⟩ := correction hl hk hr had hdiv
      (fun t ht => ⟨(hK t ht).1, (hK t ht).2.1, (hK t ht).2.2.1⟩) hsum
    have hsmall : Bounded (l ^ k - 1) (r - total C).den := by
      intro a j ha hj haj
      have hh := hbound a j ha hj haj
      by_contra! hle
      have heq : a ^ j = l ^ k := by omega
      have hh : l ^ k ∣ (r - total C).den := by rwa [← heq]
      exact hnot hh
    obtain ⟨S, hS, hSbudget, hden⟩ :=
      ih (l ^ k - 1) hprev (hprev.trans hb) (r - total C) hsmall had'
    have hdis : Disjoint C S := disjoint_left.mpr fun d hdC hdS =>
      (Nat.not_le_of_lt hprev) ((hS d hdS).2.2.1 l k hl hk (hCdiv d hdC))
    refine ⟨C ∪ S, ?_, ?_, ?_⟩
    · intro d hd
      rcases mem_union.mp hd with hd | hd
      · refine ⟨?_, ?_, hCB d hd, ?_⟩
        · obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
          have ht0 : 0 < t := Nat.pos_of_ne_zero (fun hz => (hK t ht).2.1 (hz ▸ dvd_zero l))
          exact Nat.mul_pos hqpos ht0
        · obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
          exact (hK t ht).2.2.2
        · intro h
          exact h6 (bounded_sixty l k hl hk ((hCdiv d hd).trans h))
      · obtain ⟨hd0, hdn, hBd, h60⟩ := hS d hd
        exact ⟨hd0, hdn, bounded_mono hprev.le hBd, h60⟩
    · rw [total_union hdis]
      change total C ≤ _ at hcost
      linarith
    · rw [total_union hdis, ← sub_sub]
      exact hden

/-- Greedy selection among the proper reciprocal weights of denominator 60. -/
private def sixtyGreedy : List ℕ → ℕ → Finset ℕ
  | [], _ => ∅
  | d :: ds, k => if 60 / d ≤ k then insert d (sixtyGreedy ds (k - 60 / d))
    else sixtyGreedy ds k

private def sixtyWitness (k : ℕ) : Finset ℕ :=
  sixtyGreedy [2,3,4,5,6,10,12,15,20,30,60] k

private theorem sixtyCertified : ∀ k : Fin 60,
    (∀ d ∈ sixtyWitness k, 0 < d ∧ d ∣ 60) ∧ total (sixtyWitness k) = (k.val : ℚ) / 60 := by
  decide +kernel

private theorem sixty_finish {r : ℚ} (h0 : 0 ≤ r) (h1 : r < 1) (hd : r.den ∣ 60) :
    ∃ S : Finset ℕ, (∀ d ∈ S, 0 < d ∧ d ∣ 60) ∧ total S = r := by
  obtain ⟨b, hb⟩ := hd
  have hnum : 0 ≤ r.num := by exact Rat.num_nonneg.mpr h0
  let k := r.num.toNat * b
  have hk : r = (k : ℚ) / 60 := by
    have hb' : (60 : ℚ) = (r.den : ℚ) * b := by exact_mod_cast hb
    have hk' : (k : ℚ) = (r.num : ℚ) * b := by
      have h : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg hnum
      have h' : (r.num.toNat : ℚ) = (r.num : ℚ) := by exact_mod_cast h
      rw [show k = r.num.toNat * b from rfl, Nat.cast_mul, h']
    rw [hb', hk']
    conv_lhs => rw [← r.num_div_den]
    have hb0 : (b : ℚ) ≠ 0 := by
      have h : b ≠ 0 := by rintro rfl; simp at hb
      exact_mod_cast h
    field_simp
  have hk60 : k < 60 := by
    rw [hk, div_lt_iff₀ (by norm_num : (0 : ℚ) < 60), one_mul] at h1
    exact_mod_cast h1
  obtain ⟨hS, hsum⟩ := sixtyCertified ⟨k, hk60⟩
  exact ⟨sixtyWitness k, hS, hsum.trans hk.symm⟩

private def smallWitness : ℕ → Finset ℕ
  | 6 => {2, 3, 6}
  | 12 => {2, 4, 6, 12}
  | 15 => {2, 3, 10, 15}
  | 18 => {2, 3, 9, 18}
  | 20 => {2, 4, 5, 20}
  | 24 => {2, 3, 8, 24}
  | 28 => {2, 3, 12, 21, 28}
  | 30 => {2, 3, 12, 20, 30}
  | 33 => {2, 3, 11, 22, 33}
  | 35 => {2, 3, 14, 15, 35}
  | 36 => {2, 3, 12, 18, 36}
  | 40 => {2, 3, 10, 24, 40}
  | 42 => {2, 3, 7, 42}
  | 45 => {2, 3, 9, 30, 45}
  | 48 => {2, 3, 12, 16, 48}
  | 52 => {2, 3, 12, 26, 39, 52}
  | 54 => {2, 3, 9, 27, 54}
  | 55 => {2, 3, 20, 22, 33, 44, 55}
  | 56 => {2, 3, 8, 42, 56}
  | 60 => {2, 3, 8, 40, 60}
  | _ => ∅

/-- For each maximal prime power, test every subset of its smaller cofactors. -/
private def smallCertificate (n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors,
    let P := p ^ n.factorization p
    (∀ l ∈ n.primeFactors, l ^ n.factorization l ≤ P) →
    (∃ T ∈ (Ico 1 (n / P)).powerset, (p : ℤ) ∣ (unitFrac (n / P) + total T).num) →
    smallWitness n ⊆ Icc 1 n ∧ n ∈ smallWitness n ∧ total (smallWitness n) = 1

private instance (n : ℕ) : Decidable (smallCertificate n) := by
  unfold smallCertificate
  infer_instance

set_option maxHeartbeats 1000000 in
private theorem smallCertified : ∀ n : Fin 61, smallCertificate n := by
  decide +kernel

private theorem greatest_bounds {n p e : ℕ}
    (hP : IsGreatest {d : ℕ | d ∣ n ∧ IsPrimePow d} (p ^ e)) : Bounded (p ^ e) n :=
  fun l k hl hk hdiv =>
    hP.2 (show l ^ k ∈ {d : ℕ | d ∣ n ∧ IsPrimePow d} from
      ⟨hdiv, (isPrimePow_nat_iff _).mpr ⟨l, k, hl, hk, rfl⟩⟩)

private theorem small_backward {n p e : ℕ} (hn : 1 < n) (h60 : n ≤ 60)
    (hp : p.Prime) (he : 0 < e)
    (hP : IsGreatest {d : ℕ | d ∣ n ∧ IsPrimePow d} (p ^ e))
    (h : ∃ T ⊆ Ico 1 (n / p ^ e), (p : ℤ) ∣ (unitFrac (n / p ^ e) + total T).num) :
    InA092671 n := by
  obtain ⟨T, hT, hnum⟩ := h
  have hn0 : n ≠ 0 := by omega
  have hep : e ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn0).mp hP.1.1
  have hfac : n.factorization p = e := by
    refine le_antisymm ?_ hep
    by_contra! h
    exact (Nat.pow_lt_pow_right hp.one_lt h).not_ge (greatest_bounds hP _ _
      hp (he.trans h) (Nat.ordProj_dvd n p))
  have hLp : ∀ l ∈ n.primeFactors, l ^ n.factorization l ≤ p ^ n.factorization p := by
    intro l hl
    have hl' := Nat.mem_primeFactors.mp hl
    rw [hfac]
    exact greatest_bounds hP l _ hl'.1
      ((hl'.1.dvd_iff_one_le_factorization hn0).mp hl'.2.1) (Nat.ordProj_dvd n l)
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, (dvd_pow_self p he.ne').trans hP.1.1, hn0⟩
  have hs := smallCertified (⟨n, by omega⟩ : Fin 61) p hmem hLp
  rw [hfac] at hs
  exact ⟨smallWitness n, hs ⟨T, mem_powerset.mpr hT, hnum⟩⟩

private theorem harmonic_bound {P : ℕ} (hP : 7 ≤ P) :
    total (Ico 1 P) ≤ (3/8 : ℚ) * P := by
  induction P, hP using Nat.le_induction with
  | base => decide +kernel
  | succ P hP ih =>
    have h : unitFrac P ≤ 3/8 :=
      (unit_antitone (by decide : 0 < 7) hP).trans (by norm_num [unitFrac])
    change ∑ d ∈ Ico 1 P, unitFrac d ≤ _ at ih
    change ∑ d ∈ Ico 1 (P+1), unitFrac d ≤ _
    rw [sum_Ico_succ_top (by omega : 1 ≤ P), Nat.cast_succ]
    linarith

/-- When the cofactor is at least the largest prime power, a single additional
cofactor suffices for cancellation modulo the prime. -/
private theorem initial_cofactors {n p e m : ℕ} (hp : p.Prime) (he : 0 < e)
    (hP : IsGreatest {d : ℕ | d ∣ n ∧ IsPrimePow d} (p ^ e))
    (hP7 : 7 ≤ p ^ e) (hm : 0 < m) (hm' : ¬ p ∣ m) (hn : p ^ e * m = n)
    {T : Finset ℕ} (hT : T ⊆ Ico 1 m) (hnum : (p : ℤ) ∣ (unitFrac m + total T).num) :
    ∃ U : Finset ℕ, U ⊆ Icc 1 m ∧ m ∈ U ∧ (p : ℤ) ∣ (total U).num ∧
      total U / ((p ^ e : ℕ) : ℚ) ≤ 3/8 ∧
      ∀ l k : ℕ, l.Prime → 0 < k → l ^ k ∣ (total U).den →
        l ^ k ≤ p ^ e ∧ (l ^ k) ^ 2 ≤ n := by
  classical
  set P := p ^ e
  have hPQ : (0 : ℚ) < P := by positivity
  by_cases hmp : m < P
  · let U := insert m T
    have hmT : m ∉ T := fun ht => (mem_Ico.mp (hT ht)).2.false
    have hU : U ⊆ Icc 1 m := by
      intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · exact mem_Icc.mpr ⟨hm, le_rfl⟩
      · have hh := mem_Ico.mp (hT hd)
        exact mem_Icc.mpr ⟨hh.1, hh.2.le⟩
    refine ⟨U, hU, mem_insert_self _ _, ?_, ?_, ?_⟩
    · have hsplit : total U = unitFrac m + total T := sum_insert hmT
      simpa only [hsplit] using hnum
    · apply (div_le_iff₀ hPQ).mpr
      exact (sum_le_sum_of_subset_of_nonneg
        (show U ⊆ Ico 1 P from fun d hd =>
          let hh := mem_Icc.mp (hU hd)
          mem_Ico.mpr ⟨hh.1, hh.2.trans_lt hmp⟩)
        (fun d _ _ => unit_nonneg d)).trans (harmonic_bound hP7)
    · intro l k hl hk hdiv
      obtain ⟨d, hd, hdd⟩ := pow_dvd_total hl hk
        (fun d hd => (mem_Icc.mp (hU hd)).1) hdiv
      have hh := mem_Icc.mp (hU hd)
      have hd' := (Nat.le_of_dvd hh.1 hdd).trans hh.2
      refine ⟨hd'.trans hmp.le, (Nat.pow_le_pow_left hd' 2).trans ?_⟩
      rw [pow_two, ← hn]
      exact Nat.mul_le_mul_right m hmp.le
  · have hPm : P ≤ m := Nat.le_of_not_gt hmp
    have : Fact p.Prime := ⟨hp⟩
    have hm0 : (m : ZMod p) ≠ 0 := fun h => hm' ((ZMod.natCast_eq_zero_iff m p).mp h)
    let z := - (m : ZMod p)⁻¹
    have hz : z ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hm0)
    obtain ⟨t, ht0, htp, htt⟩ := inv_val hp hz
    have htP : t < P := htp.trans_le (Nat.le_self_pow he.ne' _)
    have htm : t < m := htP.trans_le hPm
    have ht' : ¬ p ∣ t := fun h => inv_ne_zero hz
      (htt.symm.trans ((ZMod.natCast_eq_zero_iff t p).mpr h))
    let U : Finset ℕ := {m,t}
    have hmt : m ≠ t := htm.ne'
    have hU : U ⊆ Icc 1 m := by
      intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · exact mem_Icc.mpr ⟨hm, le_rfl⟩
      · rw [mem_singleton.mp hd]
        exact mem_Icc.mpr ⟨ht0, htm.le⟩
    obtain ⟨hden, hzsum⟩ := residue_total (K := U) (by
      intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · exact hm'
      · rwa [mem_singleton.mp hd])
    refine ⟨U, hU, mem_insert_self _ _, ?_, ?_, ?_⟩
    · apply (residue_eq_zero hden).mp
      rw [hzsum, show U = {m,t} from rfl, sum_pair hmt, htt, inv_inv]
      simp [z]
    · apply (div_le_iff₀ hPQ).mpr
      have hmle := unit_antitone (by decide : 0 < 1) hm
      have htle := unit_antitone (by decide : 0 < 1) ht0
      have hP7Q : (7 : ℚ) ≤ P := by exact_mod_cast hP7
      change ∑ d ∈ {m,t}, unitFrac d ≤ _
      rw [sum_pair hmt]
      simp only [unitFrac, one_div, Nat.cast_one, inv_one] at hmle htle ⊢
      linarith
    · intro l k hl hk hdiv
      obtain ⟨d, hd, hdd⟩ := pow_dvd_total hl hk
        (fun d hd => (mem_Icc.mp (hU hd)).1) hdiv
      have hle : l ^ k ≤ P := by
        rcases mem_insert.mp hd with heq | hd
        · rw [heq] at hdd
          have hmN : m ∣ n := by rw [← hn]; exact dvd_mul_left _ _
          exact greatest_bounds hP l k hl hk (hdd.trans hmN)
        · rw [mem_singleton.mp hd] at hdd
          exact (Nat.le_of_dvd ht0 hdd).trans htP.le
      refine ⟨hle, (Nat.pow_le_pow_left hle 2).trans ?_⟩
      rw [pow_two, ← hn]
      exact Nat.mul_le_mul_left P hPm

private theorem backward {n p e : ℕ} (hn : 1 < n) (hp : p.Prime) (he : 0 < e)
    (hP : IsGreatest {d : ℕ | d ∣ n ∧ IsPrimePow d} (p ^ e))
    (h : ∃ T ⊆ Ico 1 (n / p ^ e), (p : ℤ) ∣ (unitFrac (n / p ^ e) + total T).num) :
    InA092671 n := by
  classical
  by_cases h60 : n ≤ 60
  · exact small_backward hn h60 hp he hP h
  obtain ⟨hmul, hm, hmp⟩ := greatest_params hn hp he hP
  set P := p ^ e
  set m := n / P
  have hPpos : 0 < P := pow_pos hp.pos _
  have hP7 : 7 ≤ P := by
    by_contra! h
    exact h60 (Nat.le_of_dvd (by omega) (dvd_sixty (bounded_mono (by omega : P ≤ 6)
      (greatest_bounds hP))))
  obtain ⟨T, hT, hnum⟩ := h
  have hm2 : 2 ≤ m := by
    by_contra! h
    have h1 : m = 1 := by omega
    have hT0 : T = ∅ := by
      apply eq_empty_of_forall_notMem
      intro d hd
      have hh := mem_Ico.mp (hT hd)
      omega
    have hu : unitFrac m + total T = 1 := by simp [h1, hT0, unitFrac, total]
    rw [hu, Rat.num_one] at hnum
    exact hp.not_dvd_one (Int.natCast_dvd.mp hnum)
  obtain ⟨U, hU, hmU, hUnum, hUcost, hUden⟩ := initial_cofactors hp he hP hP7 hm hmp hmul hT hnum
  let A := U.image (fun d => P * d)
  let r := 1 - total A
  have hAden : (total A).den ∣ p ^ (e - 1) * (total U).den := by
    rw [show total A = total U / (P : ℚ) from total_image_mul _ hPpos]
    exact den_div_pow_dvd hp he hUnum
  have hpU : ¬ p ∣ (total U).den := fun hd => num_nondvd hp hd hUnum
  have hRden : ∀ l k : ℕ, l.Prime → 0 < k → l ^ k ∣ r.den →
      l ^ k < P ∧ ((l ^ k) ^ 2 ≤ n ∨ l = p) := by
    intro l k hl hk hd
    rcases pow_dvd_sub_or hl hd with hh | hh
    · exact False.elim (hl.not_dvd_one ((dvd_pow_self l hk.ne').trans (by simpa using hh)))
    rcases pow_dvd_mul_cases hl hp (total U).den_pos hpU (hh.trans hAden) with ⟨h, hk'⟩ | hD
    · subst l
      refine ⟨(Nat.pow_le_pow_right hp.pos hk').trans_lt ?_, Or.inr rfl⟩
      exact Nat.pow_lt_pow_right hp.one_lt (by omega)
    · obtain ⟨hLe, hSq⟩ := hUden l k hl hk hD
      refine ⟨lt_of_le_of_ne hLe ?_, Or.inl hSq⟩
      intro hEq
      have hPD : P ∣ (total U).den := by rwa [← hEq]
      exact hpU ((dvd_pow_self p he.ne').trans hPD)
  have hBound : Bounded (P - 1) r.den := fun l k hl hk hd => by
    have := (hRden l k hl hk hd).1
    omega
  have hAd : Admissible n p r.den := fun l k hl hk hd => (hRden l k hl hk hd).2
  obtain ⟨C, hC, hCcost, hCr⟩ := remove_large hm2 hmul (P - 1) (by omega) r hBound hAd
  have hnA : n ∈ A := mem_image.mpr ⟨m, hmU, hmul⟩
  have hAP : ∀ d ∈ A, P ∣ d := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
    exact dvd_mul_right _ _
  have hAin : A ⊆ Icc 1 n := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
    obtain ⟨ht0, htm⟩ := mem_Icc.mp (hU ht)
    exact mem_Icc.mpr ⟨Nat.mul_pos hPpos ht0, (Nat.mul_le_mul_left P htm).trans_eq hmul⟩
  have hApos : 0 < total A := by
    have hsingle : unitFrac n ≤ total A :=
      single_le_sum (f := unitFrac) (fun d _ => unit_nonneg d) hnA
    have hn0 : 0 < unitFrac n := by unfold unitFrac; positivity
    exact hn0.trans_le hsingle
  have hAfin : total A ≤ 3/8 := (total_image_mul _ hPpos).trans_le hUcost
  have hCfin : total C ≤ 5/8 := hCcost.trans (budget_le _ _)
  have hres0 : 0 ≤ r - total C := by dsimp [r]; linarith
  have hres1 : r - total C < 1 := by dsimp [r]; linarith [total_nonneg C]
  obtain ⟨R, hR, hRsum⟩ := sixty_finish hres0 hres1 (dvd_sixty hCr)
  have hdisAC : Disjoint A C := by
    apply disjoint_left.mpr
    intro d hdA hdC
    have := (hC d hdC).2.2.1 p e hp he (hAP d hdA)
    omega
  have hdisR : Disjoint (A ∪ C) R := by
    apply disjoint_left.mpr
    intro d hd hdR
    rcases mem_union.mp hd with hdA | hdC
    · exact (show ¬ P ≤ 6 by omega)
        (bounded_sixty p e hp he ((hAP d hdA).trans (hR d hdR).2))
    · exact (hC d hdC).2.2.2 (hR d hdR).2
  refine ⟨A ∪ C ∪ R, ?_, mem_union_left _ (mem_union_left _ hnA), ?_⟩
  · intro d hd
    rcases mem_union.mp hd with hd | hd
    · rcases mem_union.mp hd with hd | hd
      · exact hAin hd
      · exact mem_Icc.mpr ⟨(hC d hd).1, (hC d hd).2.1.le⟩
    · exact mem_Icc.mpr ⟨(hR d hd).1, (Nat.le_of_dvd (by decide) (hR d hd).2).trans (by omega)⟩
  · change total (A ∪ C ∪ R) = 1
    rw [total_union hdisR, total_union hdisAC, hRsum]
    dsimp [r]
    ring

end OMA.A092671Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a092671.main := by
  intro n hn p e hp he hP
  constructor
  · exact OMA.A092671Proof.forward hp he hP.1.1
  · exact OMA.A092671Proof.backward hn hp he hP
