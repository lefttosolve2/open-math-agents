import OMAReductions.R_oeis_a086469_R1_H2_R1

namespace MurthyCofactor

open Finset OMA.S_oeis_a086469

def geom (p a : ℕ) : ℕ := ∑ i ∈ range (a + 1), p ^ i

def high (q a b : ℕ) : ℕ := ∑ j ∈ Ioc a b, q ^ j

def interior (a b : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 a ×ˢ Icc 1 b).filter fun z => z.2 ≤ z.1 ∨ a < z.2

def mixed (p q a b : ℕ) : ℕ :=
  ∑ z ∈ interior a b, p ^ z.1 * q ^ z.2

def code (i : ℕ) : Multiset ℕ := if i = 0 then 0 else i ::ₘ 0

lemma mem_interior {a b i j : ℕ} :
    (i, j) ∈ interior a b ↔ (1 ≤ i ∧ i ≤ a) ∧ (1 ≤ j ∧ j ≤ b) ∧ (j ≤ i ∨ a < j) := by
  simp [interior, and_assoc]

lemma code_card {i j : ℕ} :
    (code i + code j).card = 2 ↔ 1 ≤ i ∧ 1 ≤ j := by
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [code, hi, hj]
  omega

lemma mixed_eq {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hab : a < b) :
    mixed p q a b =
      ∑ s ∈ (((p ^ a * q ^ b).divisors.image primeSignature).filter
        (fun s => s.card = 2)),
        sInf {d : ℕ | d ∈ (p ^ a * q ^ b).divisors ∧ primeSignature d = s} := by
  classical
  have hn := mul_ne_zero (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero)
  unfold mixed
  refine sum_bij (fun z _ => code z.1 + code z.2) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hij
    obtain ⟨⟨hi,hia⟩,⟨hj,hjb⟩,_⟩ := mem_interior.mp hij
    refine mem_filter.mpr ⟨mem_image.mpr ⟨p ^ i * q ^ j, ?_, ?_⟩, code_card.mpr ⟨hi,hj⟩⟩
    · exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (pow_dvd_pow p hia) (pow_dvd_pow q hjb), hn⟩
    · exact Murthy.sig_pair hp hq hpq.ne i j
  · rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl he
    have hij' := mem_interior.mp hij
    have hkl' := mem_interior.mp hkl
    change code i + code j = code k + code l at he
    rcases Murthy.pair_sig_unique (i := i) (j := j) (k := k) (l := l) he with h | h <;>
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · intro s hs
    obtain ⟨hs,hcard⟩ := mem_filter.mp hs
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
    obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hd).1
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp hu
    obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hq).mp hv
    rw [Murthy.sig_pair hp hq hpq.ne] at hcard ⊢
    have hpos := (code_card (i := i) (j := j)).mp hcard
    by_cases hor : j ≤ i ∨ a < j
    · exact ⟨(i,j), mem_interior.mpr ⟨⟨hpos.1,hi⟩,⟨hpos.2,hj⟩,hor⟩, rfl⟩
    · exact ⟨(j,i), mem_interior.mpr (by omega), add_comm (code j) (code i)⟩
  · rintro ⟨i,j⟩ hij
    obtain ⟨⟨_,hi⟩,⟨_,hj⟩,hor⟩ := mem_interior.mp hij
    exact (Murthy.pairRep (a := a) (b := b) (i := i) (j := j) hp hq hpq
      (by simpa using And.intro (And.intro hi hj) hor)).symm

lemma psigma_eq {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hab : a < b) :
    psigma (p ^ a * q ^ b) = geom p a + high q a b + mixed p q a b := by
  let u := range (a + 1) ×ˢ ({0} : Finset ℕ)
  let v := ({0} : Finset ℕ) ×ˢ Ioc a b
  have he : ((range (a + 1) ×ˢ range (b + 1)).filter
      fun z => z.2 ≤ z.1 ∨ a < z.2) = (u ∪ v) ∪ interior a b := by
    ext ⟨i,j⟩
    simp [u,v,mem_interior]
    omega
  have huv : Disjoint u v := by
    rw [Finset.disjoint_left]
    rintro ⟨i,j⟩ hij h
    simp [u,v] at hij h
    omega
  have hd : Disjoint (u ∪ v) (interior a b) := by
    rw [Finset.disjoint_left]
    rintro ⟨i,j⟩ hij h
    simp [u,v,mem_interior] at hij h
    omega
  rw [Murthy.psigma_pair_sum hp hq hpq hab.le]
  dsimp only
  rw [he, sum_union hd, sum_union huv]
  simp [u, v, geom, high, mixed]

lemma psigma_bound {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hab : a < b) : psigma (p ^ a * q ^ b) ≤ geom p a * geom q b := by
  rw [Murthy.psigma_pair_sum hp hq hpq hab.le]
  refine (sum_le_sum_of_subset (filter_subset _ _)).trans_eq ?_
  rw [sum_product]
  simp only [geom, sum_mul, mul_sum]
  exact sum_comm

lemma mixed_bound (p q a b : ℕ) :
    mixed p q a b ≤ (∑ i ∈ Icc 1 a, p ^ i) * geom q b := by
  have hsub : interior a b ⊆ Icc 1 a ×ˢ range (b + 1) := by
    rintro ⟨i,j⟩ hij
    obtain ⟨hi,⟨_,hj⟩,_⟩ := mem_interior.mp hij
    exact mem_product.mpr ⟨mem_Icc.mpr hi, mem_range.mpr (Nat.lt_succ_of_le hj)⟩
  exact (sum_le_sum_of_subset hsub).trans_eq (by
    rw [sum_product]
    simp only [geom, sum_mul, mul_sum]
    exact sum_comm)

lemma mixed_lower {p q a b : ℕ} (ha : 2 ≤ a) (hab : a < b) :
    p ^ a * q ^ (b - 1) + (∑ i ∈ Icc 1 a, p ^ i) * q ^ b ≤ mixed p q a b := by
  let row := Icc 1 a ×ˢ ({b} : Finset ℕ)
  have hsub : insert (a,b - 1) row ⊆ interior a b := by
    rintro ⟨i,j⟩ hij
    rw [mem_interior]
    simp [row] at hij
    omega
  have hnot : (a,b - 1) ∉ row := by
    simp [row]
    omega
  unfold mixed
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset hsub)
  rw [sum_insert hnot]
  simp [row, sum_mul]


lemma geom_eq {p : ℕ} (hp : 0 < p) (a : ℕ) :
    (p - 1) * geom p a + 1 = p ^ (a + 1) := by
  have he : p = (p - 1) + 1 := by omega
  induction a with
  | zero => simp [geom]; omega
  | succ a ih =>
    have hs : geom p (a + 1) = geom p a + p ^ (a + 1) := sum_range_succ _ _
    rw [hs, pow_succ p (a + 1)]
    nlinarith only [ih, congrArg (fun z => p ^ (a + 1) * z) he]

lemma geom_split (p a : ℕ) : geom p a = 1 + ∑ i ∈ Icc 1 a, p ^ i := by
  have he : range (a + 1) = insert 0 (Icc 1 a) := by
    ext i
    simp
    omega
  rw [geom, he, sum_insert (by simp), pow_zero]

lemma high_eq {q a b : ℕ} (hq : 0 < q) (hab : a < b) :
    (q - 1) * high q a b + q ^ (a + 1) = q ^ (b + 1) := by
  have he : range (b + 1) = range (a + 1) ∪ Ioc a b := by
    ext i
    simp
    omega
  have hd : Disjoint (range (a + 1)) (Ioc a b) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp at hi hj
    omega
  have hg : geom q b = geom q a + high q a b := by
    unfold geom high
    rw [he, sum_union hd]
  rw [← geom_eq hq b, hg, ← geom_eq hq a]
  ring

lemma mixed_dvd (p q a b : ℕ) : p * q ∣ mixed p q a b := by
  apply dvd_sum
  rintro ⟨i,j⟩ hij
  obtain ⟨⟨hi,_⟩,⟨hj,_⟩,_⟩ := mem_interior.mp hij
  exact mul_dvd_mul (dvd_pow_self p (by omega : i ≠ 0)) (dvd_pow_self q (by omega : j ≠ 0))

lemma required_divisibility {p q P a b : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (h : geom p a + high q a b + mixed p q a b + P * mixed p q a b =
      2 * P * (p ^ a * q ^ b)) :
    q ∣ geom p a ∧ p ∣ 1 + high q a b := by
  have hmac : p * q ∣ p ^ a * q ^ b :=
    mul_dvd_mul (dvd_pow_self p (by omega : a ≠ 0)) (dvd_pow_self q (by omega : b ≠ 0))
  have hd := mixed_dvd p q a b
  have hs : p * q ∣ geom p a + high q a b := by
    apply (Nat.dvd_add_left hd).mp
    apply (Nat.dvd_add_left (hd.trans (dvd_mul_left _ P))).mp
    rw [h]
    exact hmac.trans (dvd_mul_left _ _)
  have hhigh : q ∣ high q a b := by
    apply dvd_sum
    intro j hj
    have := (mem_Ioc.mp hj).1
    exact dvd_pow_self _ (by omega)
  constructor
  · exact (Nat.dvd_add_left hhigh).mp ((dvd_mul_left _ _).trans hs)
  · have hgeom : p ∣ ∑ i ∈ Icc 1 a, p ^ i := by
      apply dvd_sum
      intro i hi
      have := (mem_Icc.mp hi).1
      exact dvd_pow_self _ (by omega)
    have hs' := (show p ∣ p * q from dvd_mul_right _ _).trans hs
    rw [geom_split, add_right_comm] at hs'
    exact (Nat.dvd_add_left hgeom).mp hs'

lemma two_geom (a : ℕ) : geom 2 a + 1 = 2 * 2 ^ a := by
  have h := geom_eq (p := 2) (by decide) a
  simpa [pow_succ, mul_comm] using h

lemma three_five {a b B : ℕ} (ha : 5 ∣ geom 3 a) (hb : 4 * B + 5 ^ (a + 1) = 5 ^ (b + 1)) :
    ¬ 3 ∣ 1 + B := by
  have hg := geom_eq (p := 3) (by decide) a
  have he : Even (a + 1) := by
    rcases Nat.even_or_odd (a + 1) with he | ⟨k,hk⟩
    · exact he
    have hm : 3 ^ (a + 1) % 5 = 1 := by omega
    rw [hk, pow_succ, mul_comm 2 k, pow_mul, Nat.mul_mod, Nat.pow_mod (3 ^ k) 2 5] at hm
    have hlt := Nat.mod_lt (3 ^ k) (by decide : 0 < 5)
    interval_cases (3 ^ k % 5) <;> norm_num at hm
  obtain ⟨k,hk⟩ := he
  have ht : 5 ^ (a + 1) % 3 = 1 := by
    rw [hk, ← two_mul, pow_mul, Nat.pow_mod, show 5 ^ 2 % 3 = 1 by decide, one_pow]
    decide
  intro hB
  have hbad : 3 ∣ 5 ^ (b + 1) := by omega
  exact (by decide : ¬ (3 : ℕ) ∣ 5) (Nat.prime_three.dvd_of_dvd_pow hbad)

lemma triple_mersenne {q a : ℕ} (hq : q.Prime) (ha : 2 ≤ a)
    (h : 2 ^ (a + 1) = 3 * q + 1) : a = 3 ∧ q = 5 := by
  have he : Even (a + 1) := by
    rcases Nat.even_or_odd (a + 1) with he | ⟨k,hk⟩
    · exact he
    have hm : 2 ^ (a + 1) % 3 = 1 := by omega
    rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, show 2 ^ 2 % 3 = 1 by decide,
      one_pow] at hm
    norm_num at hm
  obtain ⟨k,hk⟩ := he
  let t := 2 ^ k
  have ht : 1 ≤ t := Nat.one_le_pow _ _ (by decide)
  have heq : t * t = 3 * q + 1 := by
    rw [hk, pow_add] at h
    exact h
  have ht' : 1 < t := by
    by_contra! le
    have := hq.two_le
    nlinarith
  have heq' : (t - 1) * (t + 1) = 3 * q := by
    rw [Nat.sub_mul, Nat.mul_add t t 1, mul_one, one_mul, heq]
    omega
  have hd : q ∣ (t - 1) * (t + 1) := heq'.symm ▸ dvd_mul_left _ _
  have hqt : q ≤ t + 1 := by
    rcases hq.dvd_mul.mp hd with h1 | h1
    · exact (Nat.le_of_dvd (by omega) h1).trans (by omega)
    · exact Nat.le_of_dvd (by omega) h1
  have hbound : t ≤ 4 := by
    by_contra! hl
    nlinarith
  have ha3 : a ≤ 3 := by
    by_contra! hl
    have hu : 2 ^ 5 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    nlinarith
  interval_cases a <;> norm_num at h <;> omega


lemma geom_ratio {k p : ℕ} (hk : 0 < k) (hp : k + 1 ≤ p) (a : ℕ) :
    k * geom p a < (k + 1) * p ^ a := by
  have h1 : p - 1 + 1 = p := by omega
  have h2 : k * p ≤ (k + 1) * (p - 1) := by
    nlinarith [congrArg (fun t => k * t) h1]
  have hg := geom_eq (p := p) (by omega) a
  rw [pow_succ] at hg
  have h3 : (p - 1) * (k * geom p a) < (p - 1) * ((k + 1) * p ^ a) := by
    nlinarith only [hk, Nat.mul_le_mul_right (p ^ a) h2, congrArg (fun t => k * t) hg]
  exact Nat.lt_of_mul_lt_mul_left h3

lemma odd_case {p q P a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hqP : q < P)
    (h3 : 3 ≤ p) (hab : a < b)
    (hdiv : q ∣ geom p a ∧ p ∣ 1 + high q a b)
    (hcap : 2 * P * (p ^ a * q ^ b) ≤ (P + 1) * (geom p a * geom q b)) :
    False := by
  by_cases h7 : 7 ≤ q
  · have hpl := (geom_ratio (k := 2) (by decide) h3 a).le
    have hql := (geom_ratio (k := 6) (by decide) h7 b).le
    have hP : 8 * (P + 1) ≤ 9 * P := by omega
    have h := Nat.mul_le_mul hP (Nat.mul_le_mul hpl hql)
    have hpos : 0 < P * (p ^ a * q ^ b) := by
      exact Nat.mul_pos (by omega) (Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.pow_pos hq.pos))
    nlinarith only [h, hcap, hpos]
  · have h5 : q = 5 := by
      have h4 : 4 ≤ q := by omega
      interval_cases q <;> first | rfl | norm_num at hq
    subst q
    have hp3 : p = 3 := by
      interval_cases p <;> first | rfl | norm_num at hp
    subst p
    exact three_five hdiv.1 (high_eq hq.pos hab) hdiv.2

lemma exponent_bound {q a b : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (hg : mixed 2 q a b < 2 * (2 ^ a * q ^ b)) : 2 ^ a < 2 * q := by
  have h := two_geom a
  rw [geom_split] at h
  have hl : 2 ^ a * q ^ (b - 1) < 2 * q ^ b := by
    nlinarith only [hg, mixed_lower (p := 2) (q := q) ha hab, congrArg (fun x => x * q ^ b) h]
  have he : 2 * q * q ^ (b - 1) = 2 * q ^ b := by
    rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [← he] at hl
  exact Nat.lt_of_mul_lt_mul_right hl

set_option maxRecDepth 4000 in
lemma five_case {b : ℕ} (hb : 3 < b) : 2 * (2 ^ 3 * 5 ^ b) ≤ mixed 2 5 3 b := by
  by_cases h4 : b = 4
  · subst b
    decide
  let row := Icc 1 3 ×ˢ ({b,b - 1} : Finset ℕ)
  have hsub : row ⊆ interior 3 b := by
    rintro ⟨i,j⟩ hij
    rw [mem_interior]
    simp [row] at hij
    omega
  have hsum : (∑ z ∈ row, 2 ^ z.1 * 5 ^ z.2) = 14 * (5 ^ b + 5 ^ (b - 1)) := by
    dsimp [row]
    rw [sum_product]
    have hn : b ∉ ({b - 1} : Finset ℕ) := by simp; omega
    simp only [sum_insert hn, sum_singleton, ← mul_add, ← sum_mul]
    rw [show (∑ i ∈ Icc 1 3, (2:ℕ) ^ i) = 14 by decide]
  unfold mixed
  refine le_trans ?_ (sum_le_sum_of_subset hsub)
  rw [hsum]
  have he : 5 ^ b = 5 ^ (b - 1) * 5 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  omega


lemma mersenne_case {q P a b : ℕ} (hq : q.Prime) (hP : P.Prime)
    (hq2 : 2 < q) (hqP : q < P) (he : geom 2 a = q)
    (hs : psigma (2 ^ a * q ^ b) ≤ geom 2 a * geom q b)
    (heq : psigma (2 ^ a * q ^ b) + P * mixed 2 q a b = 2 * P * (2 ^ a * q ^ b)) :
    False := by
  have hqodd := hq.eq_two_or_odd
  have hPodd := hP.eq_two_or_odd
  have hgap : q + 2 ≤ P := by omega
  have hgeom := geom_eq hq.pos b
  rw [pow_succ] at hgeom
  have htwo := two_geom a
  rw [he] at htwo hs
  have hs0 : (∑ i ∈ Icc 1 a, 2 ^ i) = q - 1 := by
    rw [geom_split] at he
    omega
  have hm := mixed_bound 2 q a b
  rw [hs0] at hm
  have hgm : mixed 2 q a b ≤ q ^ b * q := by omega
  have hlow : P * q ^ b ≤ q * geom q b := by
    nlinarith only [hs, heq, Nat.mul_le_mul_left P hgm, congrArg (fun t => P * q ^ b * t) htwo]
  have hstrict : (q - 1) * P * q ^ b < q * q * q ^ b := by
    nlinarith only [hq2, Nat.mul_le_mul_left (q - 1) hlow, congrArg (fun t => q * t) hgeom]
  have habs := Nat.lt_of_mul_lt_mul_right hstrict
  have hr : q - 1 + 1 = q := by omega
  nlinarith only [habs, hq2, Nat.mul_le_mul_left (q - 1) hgap, hr, congrArg (fun t => q * t) hr]

lemma even_case {q P a b : ℕ} (hq : q.Prime) (hP : P.Prime)
    (hq2 : 2 < q) (hqP : q < P) (ha : 2 ≤ a) (hab : a < b) (hd : q ∣ geom 2 a)
    (hs : psigma (2 ^ a * q ^ b) ≤ geom 2 a * geom q b)
    (hg : mixed 2 q a b < 2 * (2 ^ a * q ^ b))
    (heq : psigma (2 ^ a * q ^ b) + P * mixed 2 q a b = 2 * P * (2 ^ a * q ^ b)) :
    False := by
  have hbound := exponent_bound ha hab hg
  obtain ⟨x,hx⟩ := hd
  have htwo := two_geom a
  have hx4 : x < 4 := by
    by_contra! hx'
    have := Nat.mul_le_mul_left q hx'
    omega
  have hor : geom 2 a = q ∨ geom 2 a = 3 * q := by
    interval_cases x <;> omega
  rcases hor with h | h
  · exact mersenne_case hq hP hq2 hqP h hs heq
  · have h3 : 2 ^ (a + 1) = 3 * q + 1 := by rw [pow_succ]; omega
    obtain ⟨rfl,rfl⟩ := triple_mersenne hq ha h3
    exact (not_lt_of_ge (five_case hab)) hg

lemma no_pair {p q P a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hP : P.Prime)
    (hpq : p < q) (hqP : q < P) (ha : 2 ≤ a) (hab : a < b) :
    psigma (p ^ a * q ^ b) ≠ P * (2 * (p ^ a * q ^ b) - mixed p q a b) := by
  intro he
  have hs := psigma_bound hp hq hpq hab
  have hg : mixed p q a b < 2 * (p ^ a * q ^ b) := by
    by_contra! hle
    rw [Nat.sub_eq_zero_of_le hle, mul_zero] at he
    have hpos := OMA.R_oeis_a086469_R1_H2_R1.positive_psigma
      (mul_ne_zero (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero))
    exact hpos.ne' he
  have heq : psigma (p ^ a * q ^ b) + P * mixed p q a b = 2 * P * (p ^ a * q ^ b) := by
    rw [he, ← mul_add, Nat.sub_add_cancel hg.le]
    ring
  have hsum := psigma_eq hp hq hpq hab
  have hdiv := required_divisibility (p := p) (q := q) (P := P) ha hab (by rw [← hsum, heq])
  by_cases hp2 : p = 2
  · subst p
    exact even_case hq hP hpq hqP ha hab hdiv.1 hs hg heq
  · have h3 : 3 ≤ p := by have := hp.two_le; omega
    have hm : mixed p q a b ≤ geom p a * geom q b := by omega
    apply odd_case hp hq hpq hqP h3 hab hdiv
    nlinarith only [heq, hs, Nat.mul_le_mul_left P hm]

end MurthyCofactor

open MurthyCofactor

theorem OMA.solution : OMA.R_oeis_a086469_R1_H2_R1.H1 := by
  intro m P hm hcard ha hlarge hP hmax he
  obtain ⟨q,hq,hqm,hab⟩ := hlarge
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpq : p < q := by
    have hle : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqm
    change m.factorization p < m.factorization q at hab
    exact lt_of_le_of_ne hle (fun eq => (Nat.ne_of_lt hab) (congrArg m.factorization eq))
  have h0 : m ≠ 0 := by omega
  have hqmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hqm,h0⟩
  have hpmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,Nat.minFac_dvd m,h0⟩
  have hsupport : ({p,q} : Finset ℕ) = m.primeFactors := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset hpmem (Finset.singleton_subset_iff.mpr hqmem)
    · simp [hcard, hpq.ne]
  have hmrep : m = p ^ (m.factorization p) * q ^ (m.factorization q) := by
    have hprod := Nat.prod_primeFactors_pow_factorization h0
    rw [← hsupport] at hprod
    simpa [hpq.ne] using hprod
  rw [hcard, hmrep, ← mixed_eq hp hq hpq hab] at he
  exact no_pair hp hq hP hpq (hmax q hqmem) ha hab he

