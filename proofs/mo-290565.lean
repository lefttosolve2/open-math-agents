import OMAStatements.S_mo_290565
import Mathlib.NumberTheory.LSeries.PrimesInAP

open OMA.S_mo_290565

namespace MO290565

private structure Block where
  a : ℕ
  d : ℕ
  w : ℕ

private def endBlock (m : ℕ) : Block := ⟨m, 1, 0⟩

private def Good (m b : ℕ) (x y : Block) : Prop :=
  x.a < y.a ∧ y.a ≤ m ∧ 0 < x.d ∧
    m ∣ 2 * x.a * x.d ∧ x.d * x.w ≤ b ∧
    (x.a * b)^2 + (x.d * x.w * m)^2 < (y.a * b)^2

private instance (m b : ℕ) (x y : Block) : Decidable (Good m b x y) :=
  inferInstanceAs (Decidable (_ ∧ _∧ _∧ _∧ _∧ _))

private def Valid (m b : ℕ) (last : Block) : List Block → Prop
  | [] => True
  | x :: xs => Good m b x (xs.headD last) ∧ Valid m b last xs

private instance (m b : ℕ) (last : Block) (xs : List Block) :
    Decidable (Valid m b last xs) := by
  induction xs with
  | nil => exact isTrue trivial
  | cons x xs ih =>
    change Decidable (Good m b x (xs.headD last) ∧ Valid m b last xs)
    infer_instance

private theorem valid_append (m b : ℕ) (last : Block) (xs ys : List Block)
    (hx : Valid m b (ys.headD last) xs) (hy : Valid m b last ys) :
    Valid m b last (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    change Good m b x (xs.headD (ys.headD last)) ∧ _ at hx
    change Good m b x ((xs ++ ys).headD last) ∧ _
    refine ⟨?_, ih hx.2⟩
    have he : (xs ++ ys).headD last = xs.headD (ys.headD last) := by
      cases xs <;> rfl
    exact he ▸ hx.1

private theorem index_upper {a a' m q z : ℕ}
    (ha : a < a') (hz : z + 2 ≤ m*q) : a*m*q + z + 2 ≤ a'*m*q := calc
  a*m*q + z + 2 ≤ a*m*q + m*q := by omega
  _ = (a+1)*m*q := by ring
  _ ≤ a'*m*q := Nat.mul_le_mul_right q (Nat.mul_le_mul_right m (Nat.succ_le_of_lt ha))

private theorem cancel_square_factor {b u v : ℕ} (hb : 0 < b)
    (h : b^2*u ≤ b^2*v) : u ≤ v :=
  Nat.le_of_mul_le_mul_left h (by positivity)

private theorem block_estimates {m b p q r k : ℕ}
    (hm : 0 < m) (hb : 0 < b) (hp : p + 1 = m^2 * q)
    (hr : r^2 ≤ p) (hk : b * k ≤ r) (hq : 4 * b^2 * (r + 1) ≤ q)
    {x y : Block} (h : Good m b x y) :
    ∃ c : ℕ, 2 * x.a * x.d = m * c ∧
      ∀ t < x.w * k, x.a * m * q + x.d * t + 2 ≤ y.a * m * q ∧
        x.a^2 * q + c * t + (x.d * t)^2 + 2 ≤ y.a^2 * q := by
  rcases h with ⟨hxy, hym, hd, ⟨c, hc⟩, hdw, hgap⟩
  refine ⟨c, hc, fun t ht => ?_⟩
  have hdt : x.d * t ≤ r := calc
    x.d * t ≤ (x.d * x.w) * k := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.le_of_lt ht)
    _ ≤ b * k := Nat.mul_le_mul_right _ hdw
    _ ≤ r := hk
  have hq' : 4 * (r+1) ≤ q := by
    calc
      4 * (r+1) ≤ (4 * (r+1)) * b^2 := Nat.le_mul_of_pos_right _ (by positivity)
      _ = 4 * b^2 * (r+1) := by ring
      _ ≤ q := hq
  have hmqr : x.d * t + 2 ≤ m * q := by
    have hm' : q ≤ m * q := Nat.le_mul_of_pos_left _ hm
    omega
  constructor
  · exact index_upper hxy hmqr
  · have hc' : c ≤ 2 * x.d := by
      apply Nat.le_of_mul_le_mul_left _ hm
      rw [← hc]
      calc
        2 * x.a * x.d ≤ 2 * m * x.d := by gcongr; omega
        _ = m * (2 * x.d) := by ring
    have hct : c * t ≤ 2 * r := calc
      c * t ≤ (2 * x.d) * t := Nat.mul_le_mul_right _ hc'
      _ = 2 * (x.d * t) := by ring
      _ ≤ 2 * r := Nat.mul_le_mul_left _ hdt
    have hlin : b^2 * (c*t+2) ≤ q := calc
      b^2 * (c*t+2) ≤ b^2 * (2 * r + 2) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 4 * b^2 * (r+1) := by nlinarith
      _ ≤ q := hq
    have hprod : b * (x.d * t) ≤ (x.d * x.w) * r := calc
      b * (x.d * t) ≤ b * (x.d * (x.w*k)) := by gcongr
      _ = (x.d * x.w) * (b*k) := by ring
      _ ≤ (x.d * x.w) * r := Nat.mul_le_mul_left _ hk
    have hquad : b^2 * (x.d*t)^2 ≤ (x.d*x.w*m)^2 * q := calc
      b^2 * (x.d*t)^2 = (b*(x.d*t))^2 := by ring
      _ ≤ ((x.d*x.w)*r)^2 := by gcongr
      _ = (x.d*x.w)^2 * r^2 := by ring
      _ ≤ (x.d*x.w)^2 * p := Nat.mul_le_mul_left _ hr
      _ ≤ (x.d*x.w)^2 * (p+1) := by gcongr; omega
      _ = (x.d*x.w*m)^2 * q := by rw [hp]; ring
    apply cancel_square_factor hb
    calc
      b^2 * (x.a^2*q + c*t + (x.d*t)^2 + 2) =
          (x.a*b)^2*q + b^2 * (c*t+2) + b^2 * (x.d*t)^2 := by ring
      _ ≤ (x.a*b)^2*q + q + (x.d*x.w*m)^2*q := by omega
      _ = ((x.a*b)^2 + (x.d*x.w*m)^2 + 1)*q := by ring
      _ ≤ (y.a*b)^2*q := Nat.mul_le_mul_right q hgap
      _ = b^2 * (y.a^2*q) := by ring

private def blockEmbedding (m q : ℕ) (x : Block) (hd : 0 < x.d) : ℕ ↪ ℕ :=
  ⟨fun t => x.a * m * q + x.d * t, fun _ _ h =>
    mul_left_cancel₀ (Nat.ne_of_gt hd) (Nat.add_left_cancel h)⟩

-- If p + 1 = m²q, squaring a block index modulo p leaves a quadratic in the offset.
private theorem block_chain {m b p q r k : ℕ}
    (hm : 0 < m) (hb : 0 < b) (hp : p + 1 = m^2 * q)
    (hr : r^2 ≤ p) (hk : b * k ≤ r) (hq : 4 * b^2 * (r + 1) ≤ q)
    {x y : Block} (h : Good m b x y) :
    ∃ s : Finset ℕ, s.card = x.w * k ∧
      (∀ z ∈ s, x.a*m*q ≤ z ∧ z < y.a*m*q ∧ z < p ∧
        x.a^2*q ≤ z^2 % p ∧ z^2 % p < y.a^2*q) ∧
      (∀ u ∈ s, ∀ v ∈ s, u < v → u^2 % p ≤ v^2 % p) := by
  obtain ⟨c, hc, he⟩ := block_estimates hm hb hp hr hk hq h
  have hd := h.2.2.1
  let f := blockEmbedding m q x hd
  let s := (Finset.range (x.w*k)).map f
  have hbndx : y.a*m*q ≤ p+1 := calc
    y.a*m*q ≤ m*m*q := by gcongr; exact h.2.1
    _ = p+1 := by rw [hp]; ring
  have hbndy : y.a^2*q ≤ p+1 := by rw [hp]; gcongr; exact h.2.1
  have hres (t : ℕ) (ht : t < x.w*k) :
      (f t)^2 % p = x.a^2*q + c*t + (x.d*t)^2 := by
    have hlim : x.a^2*q + c*t + (x.d*t)^2 < p := by
      have := (he t ht).2
      omega
    change (x.a*m*q + x.d*t)^2 % p = _
    have hexp :
        (x.a*m*q + x.d*t)^2 =
          m^2*q * (x.a^2*q + c*t) + (x.d*t)^2 := calc
      _ = m^2*q * (x.a^2*q) + (2*x.a*x.d)*m*q*t + (x.d*t)^2 := by ring
      _ = _ := by rw [hc]; ring
    rw [← hp] at hexp
    have hrewrite :
        (p+1) * (x.a^2*q+c*t) + (x.d*t)^2 =
          p * (x.a^2*q+c*t) + (x.a^2*q+c*t + (x.d*t)^2) := by ring
    rw [hexp, hrewrite, Nat.mul_add_mod, Nat.mod_eq_of_lt hlim]
  refine ⟨s, by simp [s], ?_, ?_⟩
  · intro z hz
    simp only [s, Finset.mem_map, Finset.mem_range] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    rw [hres t ht]
    obtain ⟨hi, hj⟩ := he t ht
    change x.a*m*q ≤ x.a*m*q+x.d*t ∧ x.a*m*q+x.d*t < y.a*m*q ∧
      x.a*m*q+x.d*t < p ∧ _
    omega
  · intro u hu v hv huv
    simp only [s, Finset.mem_map, Finset.mem_range] at hu hv
    obtain ⟨i, hi, rfl⟩ := hu
    obtain ⟨j, hj, rfl⟩ := hv
    have hij : i ≤ j := by
      by_contra hn
      have hji : x.d*j ≤ x.d*i := Nat.mul_le_mul_left _ (by omega)
      change x.a*m*q+x.d*i < x.a*m*q+x.d*j at huv
      omega
    rw [hres i hi, hres j hj]
    gcongr

private theorem list_chain {m b p q r k : ℕ}
    (hm : 0 < m) (hb : 0 < b) (hp : p + 1 = m^2 * q)
    (hr : r^2 ≤ p) (hk : b * k ≤ r) (hq : 4 * b^2 * (r + 1) ≤ q)
    (xs : List Block) (h : Valid m b (endBlock m) xs) :
    ∃ s : Finset ℕ, s.card = (xs.map Block.w).sum * k ∧
      (∀ z ∈ s, (xs.headD (endBlock m)).a*m*q ≤ z ∧ z < p ∧
        (xs.headD (endBlock m)).a^2*q ≤ z^2 % p) ∧
      (∀ u ∈ s, ∀ v ∈ s, u < v → u^2 % p ≤ v^2 % p) := by
  induction xs with
  | nil => exact ⟨∅, by simp, by simp, by simp⟩
  | cons x xs ih =>
    change Good m b x (xs.headD (endBlock m)) ∧ Valid m b (endBlock m) xs at h
    obtain ⟨s, hs, hsBounds, hsMono⟩ := block_chain hm hb hp hr hk hq h.1
    obtain ⟨t, ht, htBounds, htMono⟩ := ih h.2
    have hdisj : Disjoint s t := Finset.disjoint_left.mpr fun z hz hz' =>
      (not_le_of_gt (hsBounds z hz).2.1) (htBounds z hz').1
    have hxl : x.a*m*q ≤ (xs.headD (endBlock m)).a*m*q := by
      gcongr
      exact h.1.1.le
    have hyl : x.a^2*q ≤ (xs.headD (endBlock m)).a^2*q := by
      gcongr
      exact h.1.1.le
    refine ⟨s ∪ t, ?_, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hs, ht]
      simp [add_mul]
    · intro z hz
      change x.a*m*q ≤ z ∧ z < p ∧ x.a^2*q ≤ z^2 % p
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨h₁, _, h₂, h₃, _⟩ := hsBounds z hz
        exact ⟨h₁, h₂, h₃⟩
      · obtain ⟨h₁, h₂, h₃⟩ := htBounds z hz
        exact ⟨hxl.trans h₁, h₂, hyl.trans h₃⟩
    · intro u hu v hv huv
      rcases Finset.mem_union.mp hu with hu | hu <;>
        rcases Finset.mem_union.mp hv with hv | hv
      · exact hsMono u hu v hv huv
      · exact (hsBounds u hu).2.2.2.2.le.trans (htBounds v hv).2.2
      · exact False.elim ((not_lt_of_ge ((hsBounds v hv).2.1.le.trans
            (htBounds u hu).1)) huv)
      · exact htMono u hu v hv huv

private theorem lis_bound {m b p q r k : ℕ}
    (hm : 0 < m) (hb : 0 < b) (hp : p + 1 = m^2 * q)
    (hr : r^2 ≤ p) (hk : b * k ≤ r) (hq : 4 * b^2 * (r + 1) ≤ q)
    (xs : List Block) (h : Valid m b (endBlock m) xs) :
    (xs.map Block.w).sum * k ≤ squareLIS p := by
  classical
  obtain ⟨s, hs, hbounds, hmono⟩ := list_chain hm hb hp hr hk hq xs h
  rw [← hs]
  unfold squareLIS
  apply Finset.le_sup (f := Finset.card)
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hmono⟩
  intro z hz
  exact Finset.mem_range.mpr (hbounds z hz).2.1

private theorem refute_of_certificate {m b : ℕ} (hm : 0 < m) (hb : 0 < b)
    (xs : List Block) (h : Valid m b (endBlock m) xs)
    (hweight : 2005 * b ≤ 1000 * (xs.map Block.w).sum) :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p →
      |(squareLIS p : ℝ) / Real.sqrt p - 2| < ε) := by
  intro hlimit
  obtain ⟨N, hN⟩ := hlimit (1/1000) (by norm_num)
  let R := 8 * (m^2*b^2+1) + 1000*b
  have hcop : IsCoprime (-1 : ℤ) (↑(m^2) : ℤ) := ⟨-1, 0, by ring⟩
  obtain ⟨p, hpbig, hprime, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq (max N (R^2)) (q := m^2) (a := -1)
      (by positivity) hcop
  have hNatDvd : m^2 ∣ p+1 := by
    have hIntDvd : (↑(m^2) : ℤ) ∣ (p:ℤ)+1 := by
      convert Int.modEq_iff_dvd.mp hmod.symm using 1 <;> omega
    exact_mod_cast hIntDvd
  obtain ⟨q, hp⟩ := hNatDvd
  let r := p.sqrt
  let k := r / b
  have hpN : N ≤ p := le_trans (le_max_left _ _) hpbig.le
  have hRp : R^2 ≤ p := le_trans (le_max_right _ _) hpbig.le
  have hRr : R ≤ r := Nat.le_sqrt'.mpr hRp
  have hsmall : 8*(m^2*b^2) ≤ r := by dsimp [R] at hRr; omega
  have hrpos : 1 ≤ r := by dsimp [R] at hRr; omega
  have hr : r^2 ≤ p := Nat.sqrt_le' p
  have hk : b*k ≤ r := by simpa [k, Nat.mul_comm] using Nat.div_mul_le_self r b
  have hkr : r < b*(k+1) := by
    rw [Nat.mul_comm b (k+1), ← Nat.div_lt_iff_lt_mul hb]
    exact Nat.lt_succ_self k
  have hkbig : 1000 ≤ k := by
    apply (Nat.le_div_iff_mul_le hb).mpr
    dsimp [R] at hRr
    omega
  have hq : 4*b^2*(r+1) ≤ q := by
    apply cancel_square_factor hm
    calc
      m^2 * (4*b^2*(r+1)) = (4*(m^2*b^2))*(r+1) := by ring
      _ ≤ (4*(m^2*b^2))*(2*r) := Nat.mul_le_mul_left _ (by omega)
      _ = (8*(m^2*b^2))*r := by ring
      _ ≤ r*r := Nat.mul_le_mul_right _ hsmall
      _ ≤ p+1 := by rw [← pow_two]; omega
      _ = m^2*q := hp
  have hcnt := lis_bound hm hb hp hr hk hq xs h
  have hsqrt : Real.sqrt (p:ℝ) < (b:ℝ)*((k:ℝ)+1) := by
    have hsq : (p:ℝ) < ((r:ℝ)+1)^2 := by
      exact_mod_cast Nat.lt_succ_sqrt' p
    have hs : Real.sqrt (p:ℝ) < (r:ℝ)+1 := by
      have hsq' := Real.sq_sqrt (by positivity : 0 ≤ (p:ℝ))
      have hnon := Real.sqrt_nonneg (p:ℝ)
      nlinarith [sq_nonneg (Real.sqrt (p:ℝ) - ((r:ℝ)+1))]
    have hh : (r:ℝ)+1 ≤ (b:ℝ)*((k:ℝ)+1) := by
      exact_mod_cast Nat.succ_le_of_lt hkr
    exact hs.trans_le hh
  let total := (xs.map Block.w).sum
  have hc : (total:ℝ) * (k:ℝ) ≤ (squareLIS p:ℝ) := by exact_mod_cast hcnt
  have hw : 2005 * (b:ℝ) ≤ 1000 * (total:ℝ) := by exact_mod_cast hweight
  have hkb : (1000:ℝ) ≤ k := by exact_mod_cast hkbig
  have hscale : (2001:ℝ)*((k:ℝ)+1) ≤ 2005*(k:ℝ) := by linarith
  have hwk := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ (k:ℝ))
  have hbk := mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ (b:ℝ))
  have hlow : (2001/1000:ℝ) * Real.sqrt (p:ℝ) ≤ (squareLIS p:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hsqrt.le (by norm_num : (0:ℝ) ≤ 2001)
    nlinarith only [hh, hwk, hbk, hc]
  have hpos : 0 < Real.sqrt (p:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hprime.pos)
  have hquot := (le_div_iff₀ hpos).2 hlow
  have hnear := (abs_lt.mp (hN p hprime hpN)).2
  linarith

-- Each entry records a rational center, a stride, and a block length multiplier.
-- Consecutive entries are certified using integer inequalities in Good.
-- The search chose the centers. The proof checks each gap and the sum of the weights.
private def denominator : ℕ := 9927190744328837460487688500557867460833365925940964347911648000
private def scale : ℕ := 10000000

private def center (a d stride weight : ℕ) : Block :=
  ⟨a * (denominator / d), stride, weight⟩

private def chunk0 : List Block :=
  [center 0 1 1 1666666, center 1 6 3 213697, center 5 28 14 12934,
   center 7 39 39 2174, center 23 128 64 1656, center 9 50 25 5661,
   center 13 72 36 2870, center 17 94 47 1733, center 21 116 58 1159,
   center 25 138 69 830, center 29 160 80 623, center 33 182 91 485,
   center 37 204 102 1247, center 2 11 11 21383, center 11 60 30 3724,
   center 9 49 49 1515, center 25 136 68 819, center 16 87 87 1212,
   center 7 38 19 7646, center 17 92 46 1612, center 27 146 73 1327,
   center 5 27 27 5188, center 13 70 35 3175, center 8 43 43 2142,
   center 19 102 51 1543, center 11 59 59 1164, center 25 134 67 909,
   center 14 75 75 730, center 31 166 83 599, center 17 91 91 500,
   center 37 198 99 578, center 43 230 115 1240, center 3 16 8 41924,
   center 4 21 21 7784, center 13 68 34 3218, center 9 47 47 1753,
   center 23 120 60 1102, center 14 73 73 757, center 33 172 86 552,
   center 19 99 99 1234, center 5 26 13 16830, center 6 31 31 3642,
   center 19 98 49 1568, center 13 67 67 871, center 33 170 85 1325,
   center 7 36 18 9025, center 8 41 41 2103, center 25 128 64 925,
   center 17 87 87 1136, center 9 46 23 5618, center 10 51 51 1368,
   center 31 158 79 1192, center 11 56 28 5210, center 13 66 33 3799,
   center 15 76 38 2893, center 17 86 43 2276, center 19 96 48 1838,
   center 21 106 53 1515, center 23 116 58 1270, center 25 126 63 1080,
   center 27 136 68 930, center 29 146 73 809, center 31 156 78 710,
   center 33 166 83 628]

private def chunk1 : List Block :=
  [center 35 176 88 560, center 37 186 93 502, center 39 196 98 453,
   center 41 206 103 567, center 45 226 113 568, center 51 256 128 1379,
   center 1 5 5 97724, center 7 34 17 12035, center 6 29 29 4551,
   center 17 82 41 2383, center 11 53 53 1464, center 27 130 65 991,
   center 16 77 77 715, center 37 178 89 540, center 21 101 101 1297,
   center 5 24 12 19752, center 13 62 31 3753, center 21 100 50 1560,
   center 29 138 69 852, center 37 176 88 1274, center 4 19 19 8264,
   center 19 90 45 1806, center 15 71 71 1507, center 11 52 26 6043,
   center 7 33 33 3843, center 17 80 40 2658, center 10 47 47 1948,
   center 23 108 54 1489, center 13 61 61 1175, center 29 136 68 951,
   center 16 75 75 785, center 35 164 82 659, center 19 89 89 561,
   center 41 192 96 484, center 22 103 103 578, center 25 117 117 1381,
   center 3 14 7 52306, center 5 23 23 6772, center 17 78 39 2585,
   center 12 55 55 1359, center 31 142 71 837, center 19 87 87 1440,
   center 7 32 16 11422, center 9 41 41 2197, center 29 132 66 1748,
   center 11 50 25 6439, center 15 68 34 3614, center 19 86 43 2312,
   center 23 104 52 1606, center 27 122 61 1180, center 31 140 70 904,
   center 35 158 79 714, center 39 176 88 579, center 43 194 97 649,
   center 51 230 115 1273, center 2 9 9 32491, center 13 58 29 4332,
   center 11 49 49 1663, center 31 138 69 876, center 20 89 89 1262,
   center 9 40 20 9533, center 7 31 31 4249, center 19 84 42 2400,
   center 12 53 53 1541]

private def chunk2 : List Block :=
  [center 29 128 64 1073, center 17 75 75 790, center 39 172 86 606,
   center 22 97 97 479, center 49 216 108 1280, center 5 22 11 22119,
   center 8 35 35 3006, center 27 118 59 1158, center 19 83 83 1291,
   center 11 48 24 6697, center 17 74 37 3012, center 23 100 50 1709,
   center 29 126 63 1100, center 35 152 76 767, center 41 178 89 566,
   center 47 204 102 1292, center 3 13 13 19397, center 13 56 28 4961,
   center 10 43 43 2246, center 27 116 58 1278, center 17 73 73 824,
   center 41 176 88 576, center 24 103 103 1192, center 7 30 15 14715,
   center 15 64 32 3821, center 23 98 49 1738, center 31 132 66 992,
   center 39 166 83 641, center 47 200 100 1176, center 4 17 17 11544,
   center 17 72 36 3034, center 13 55 55 1385, center 35 148 74 792,
   center 22 93 93 1244, center 9 38 19 9297, center 19 80 40 2467,
   center 29 122 61 1130, center 39 164 82 1433, center 5 21 21 7648,
   center 21 88 44 2045, center 16 67 67 939, center 43 180 90 1193,
   center 11 46 23 6401, center 23 96 48 1722, center 35 146 73 1570,
   center 6 25 25 5437, center 25 104 52 1471, center 19 79 79 1344,
   center 13 54 27 4675, center 27 112 56 1270, center 41 170 85 1163,
   center 7 29 29 4062, center 29 120 60 1900, center 15 62 31 3563,
   center 31 128 64 1673, center 8 33 33 4392, center 17 70 35 3914,
   center 9 37 37 3510, center 19 78 39 3165, center 10 41 41 2869,
   center 21 86 43 2613, center 11 45 45 2389, center 23 94 47 2193,
   center 12 49 49 2020]

private def chunk3 : List Block :=
  [center 25 102 51 1867, center 13 53 53 1731, center 27 110 55 1609,
   center 14 57 57 1499, center 29 118 59 1400, center 15 61 61 1311,
   center 31 126 63 1230, center 16 65 65 1156, center 33 134 67 1089,
   center 17 69 69 1027, center 35 142 71 971, center 18 73 73 919,
   center 37 150 75 871, center 19 77 77 827, center 39 158 79 786,
   center 20 81 81 748, center 41 166 83 712, center 21 85 85 680,
   center 43 174 87 649, center 22 89 89 620, center 45 182 91 594,
   center 23 93 93 568, center 47 190 95 545, center 24 97 97 523,
   center 49 198 99 502, center 25 101 101 482, center 51 206 103 464,
   center 26 105 105 447, center 53 214 107 430, center 27 109 109 581,
   center 28 113 113 541, center 29 117 117 505, center 30 121 121 473,
   center 31 125 125 539, center 65 262 131 563, center 69 278 139 556,
   center 37 149 149 1940, center 1 4 2 605402, center 5 18 9 39118,
   center 7 25 25 6614, center 23 82 41 2672, center 16 57 57 1441,
   center 41 146 73 900, center 25 89 89 616, center 59 210 105 1231,
   center 9 32 16 13278, center 11 39 39 2769, center 35 124 62 1180,
   center 24 85 85 1414, center 13 46 23 6622, center 15 53 53 1513,
   center 47 166 83 1284, center 17 60 30 5327, center 21 74 37 3569,
   center 25 88 44 2557, center 29 102 51 1922, center 33 116 58 1497,
   center 37 130 65 1199, center 41 144 72 982, center 45 158 79 819,
   center 49 172 86 694, center 53 186 93 595, center 57 200 100 516,
   center 61 214 107 620]

private def chunk4 : List Block :=
  [center 69 242 121 583, center 81 284 142 1193, center 2 7 7 56737,
   center 15 52 26 6041, center 13 45 45 2225, center 37 128 64 1152,
   center 24 83 83 704, center 59 204 102 1197, center 11 38 19 9191,
   center 29 100 50 1692, center 47 162 81 1327, center 9 31 31 4762,
   center 25 86 43 2578, center 16 55 55 1615, center 39 134 67 1106,
   center 23 79 79 805, center 53 182 91 612, center 30 103 103 481,
   center 67 230 115 1263, center 7 24 12 24154, center 17 58 29 5112,
   center 27 92 46 2187, center 37 126 63 1211, center 47 160 80 769,
   center 57 194 97 1376, center 5 17 17 12397, center 23 78 39 2855,
   center 18 61 61 1251, center 49 166 83 1532, center 13 44 22 7528,
   center 29 98 49 1819, center 45 152 76 1580, center 8 27 27 5052,
   center 35 118 59 2124, center 19 64 32 4950, center 11 37 37 3739,
   center 25 84 42 2924, center 14 47 47 2349, center 31 104 52 1928,
   center 17 57 57 1611, center 37 124 62 1367, center 20 67 67 1174,
   center 43 144 72 1019, center 23 77 77 893, center 49 164 82 789,
   center 26 87 87 702, center 55 184 92 629, center 29 97 97 566,
   center 61 204 102 513, center 32 107 107 466, center 67 224 112 590,
   center 73 244 122 499, center 79 264 132 515, center 44 147 147 1373,
   center 3 10 5 116003, center 11 36 18 10345, center 15 49 49 1803,
   center 49 160 80 1389, center 19 62 31 4836, center 27 88 44 2514,
   center 35 114 57 1539, center 43 140 70 1038, center 51 166 83 748,
   center 59 192 96 564]

private def chunk5 : List Block :=
  [center 67 218 109 1351, center 4 13 13 20314, center 21 68 34 3780,
   center 17 55 55 1563, center 47 152 76 852, center 30 97 97 1270,
   center 13 42 21 8178, center 31 100 50 1771, center 49 158 79 1473,
   center 9 29 29 5866, center 23 74 37 3693, center 14 45 45 2538,
   center 33 106 53 1851, center 19 61 61 1410, center 43 138 69 1109,
   center 24 77 77 896, center 53 170 85 738, center 29 93 93 619,
   center 63 202 101 527, center 34 109 109 620, center 39 125 125 1413,
   center 5 16 8 47633, center 17 54 27 5898, center 29 92 46 2232,
   center 41 130 65 1169, center 53 168 84 718, center 65 206 103 1233,
   center 6 19 19 9697, center 31 98 49 1845, center 25 79 79 1462,
   center 19 60 30 5350, center 13 41 41 2974, center 33 104 52 1892,
   center 20 63 63 1309, center 47 148 74 960, center 27 85 85 734,
   center 61 192 96 579, center 34 107 107 468, center 75 236 118 1326,
   center 7 22 11 25794, center 23 72 36 3350, center 39 122 61 1279,
   center 55 172 86 1418, center 8 25 25 7249, center 25 78 39 3193,
   center 17 53 53 1793, center 43 134 67 1147, center 26 81 81 797,
   center 61 190 95 586, center 35 109 109 1331, center 9 28 14 19456,
   center 10 31 31 4750, center 31 96 48 2119, center 21 65 65 1197,
   center 53 164 82 769, center 32 99 99 1400, center 11 34 17 13349,
   center 12 37 37 3352, center 37 114 57 1508, center 25 77 77 856,
   center 63 194 97 1334, center 13 40 20 9724, center 14 43 43 2491,
   center 43 132 66 1128]

private def chunk6 : List Block :=
  [center 29 89 89 1417, center 15 46 23 7398, center 16 49 49 1923,
   center 49 150 75 875, center 33 101 101 1104, center 17 52 26 5816,
   center 18 55 55 1530, center 55 168 84 1380, center 19 58 29 4693,
   center 20 61 61 1246, center 61 186 93 1128, center 21 64 32 3866,
   center 22 67 67 1766, center 23 70 35 4492, center 25 76 38 3824,
   center 27 82 41 3295, center 29 88 44 2869, center 31 94 47 2520,
   center 33 100 50 2232, center 35 106 53 1990, center 37 112 56 1785,
   center 39 118 59 1611, center 41 124 62 1461, center 43 130 65 1330,
   center 45 136 68 1217, center 47 142 71 1117, center 49 148 74 1030,
   center 51 154 77 952, center 53 160 80 882, center 55 166 83 820,
   center 57 172 86 765, center 59 178 89 714, center 61 184 92 669,
   center 63 190 95 628, center 65 196 98 590, center 67 202 101 556,
   center 69 208 104 525, center 71 214 107 496, center 73 220 110 469,
   center 75 226 113 621, center 79 238 119 561, center 83 250 125 509,
   center 87 262 131 562, center 93 280 140 493, center 99 298 149 1831,
   center 1 3 3 311115, center 9 26 13 20936, center 25 72 36 3552,
   center 41 118 59 1436, center 57 164 82 774, center 73 210 105 1142,
   center 8 23 23 7146, center 39 112 56 1492, center 31 89 89 1223,
   center 23 66 33 4750, center 15 43 43 2877, center 37 106 53 1929,
   center 22 63 63 1383, center 51 146 73 1040, center 29 83 83 810,
   center 65 186 93 649, center 36 103 103 532, center 79 226 113 603,
   center 93 266 133 1219]

private def chunk7 : List Block :=
  [center 7 20 10 36051, center 19 54 27 6375, center 31 88 44 2604,
   center 43 122 61 1411, center 55 156 78 884, center 67 190 95 606,
   center 79 224 112 1215, center 6 17 17 13243, center 29 82 41 2810,
   center 23 65 65 1203, center 63 178 89 1446, center 17 48 24 6826,
   center 39 110 55 1574, center 61 172 86 1341, center 11 31 31 5600,
   center 27 76 38 3793, center 16 45 45 2739, center 37 104 52 2071,
   center 21 59 59 1620, center 47 132 66 1302, center 26 73 73 1069,
   center 57 160 80 894, center 31 87 87 758, center 67 188 94 651,
   center 36 101 101 565, center 77 216 108 496, center 41 115 115 602,
   center 46 129 129 576, center 107 300 150 1229, center 5 14 7 64665,
   center 9 25 25 7322, center 31 86 43 2726, center 22 61 61 1418,
   center 57 158 79 868, center 35 97 97 586, center 83 230 115 1148,
   center 13 36 18 11482, center 17 47 47 2141, center 55 152 76 1686,
   center 21 58 29 6093, center 29 80 40 3333, center 37 102 51 2100,
   center 45 124 62 1444, center 53 146 73 1054, center 61 168 84 803,
   center 69 190 95 632, center 77 212 106 510, center 85 234 117 1436,
   center 4 11 11 27196, center 27 74 37 3381, center 23 63 63 1280,
   center 65 178 89 1411, center 19 52 26 7122, center 15 41 41 3079,
   center 41 112 56 1713, center 26 71 71 1090, center 63 172 86 755,
   center 37 101 101 553, center 85 232 116 1251, center 11 30 15 17887,
   center 25 68 34 4201, center 39 106 53 1852, center 53 144 72 1041,
   center 67 182 91 666]

private def chunk8 : List Block :=
  [center 81 220 110 1206, center 7 19 19 11313, center 31 84 42 2768,
   center 24 65 65 1236, center 65 176 88 1535, center 17 46 23 7796,
   center 37 100 50 1960, center 57 154 77 882, center 77 208 104 1104,
   center 10 27 27 5697, center 43 116 58 1461, center 33 89 89 1302,
   center 23 62 31 4344, center 49 132 66 1920, center 13 35 35 4714,
   center 29 78 39 3818, center 16 43 43 3156, center 35 94 47 2652,
   center 19 51 51 2259, center 41 110 55 1948, center 22 59 59 1697,
   center 47 126 63 1492, center 25 67 67 1321, center 53 142 71 1179,
   center 28 75 75 1058, center 59 158 79 955, center 31 83 83 866,
   center 65 174 87 789, center 34 91 91 722, center 71 190 95 663,
   center 37 99 99 611, center 77 206 103 565, center 40 107 107 524,
   center 83 222 111 487, center 43 115 115 454, center 89 238 119 591,
   center 95 254 127 520, center 101 270 135 557, center 55 147 147 1716,
   center 3 8 4 186560, center 13 34 17 12873, center 18 47 47 2188,
   center 59 154 77 1672, center 23 60 30 5747, center 33 86 43 2936,
   center 43 112 56 1780, center 53 138 69 1194, center 63 164 82 856,
   center 73 190 95 644, center 83 216 108 502, center 93 242 121 1292,
   center 5 13 13 22380, center 27 70 35 3973, center 22 57 57 1624,
   center 61 158 79 880, center 39 101 101 1305, center 17 44 22 8276,
   center 41 106 53 1758, center 65 168 84 1451, center 12 31 31 5700,
   center 31 80 40 3515, center 19 49 49 2384, center 45 116 58 1722,
   center 26 67 67 1303]

private def chunk9 : List Block :=
  [center 59 152 76 1019, center 33 85 85 820, center 73 188 94 673,
   center 40 103 103 563, center 87 224 112 477, center 47 121 121 561,
   center 54 139 139 1268, center 7 18 9 40875, center 25 64 32 4656,
   center 43 110 55 1735, center 61 156 78 903, center 79 202 101 1284,
   center 9 23 23 9326, center 29 74 37 3895, center 20 51 51 2132,
   center 51 130 65 1344, center 31 79 79 925, center 73 186 93 675,
   center 42 107 107 514, center 95 242 121 1258, center 11 28 14 20843,
   center 13 33 33 4592, center 41 104 52 1987, center 28 71 71 1106,
   center 71 180 90 704, center 43 109 109 1266, center 15 38 19 11573,
   center 17 43 43 2724, center 53 134 67 1202, center 36 91 91 1479,
   center 19 48 24 7352, center 21 53 53 1801, center 65 164 82 1574,
   center 23 58 29 5081, center 25 63 63 2160, center 27 68 34 5090,
   center 31 78 39 3902, center 35 88 44 3087, center 39 98 49 2503,
   center 43 108 54 2070, center 47 118 59 1740, center 51 128 64 1484,
   center 55 138 69 1280, center 59 148 74 1115, center 63 158 79 981,
   center 67 168 84 869, center 71 178 89 775, center 75 188 94 696,
   center 79 198 99 628, center 83 208 104 570, center 87 218 109 519,
   center 91 228 114 475, center 95 238 119 437, center 99 248 124 559,
   center 107 268 134 578, center 119 298 149 1554, center 2 5 5 123809,
   center 17 42 21 10872, center 15 37 37 3886, center 43 106 53 1987,
   center 28 69 69 1205, center 69 170 85 808, center 41 101 101 580,
   center 95 234 117 1258]

private def chunk10 : List Block :=
  [center 13 32 16 15194, center 35 86 43 2704, center 57 140 70 1106,
   center 79 194 97 1285, center 11 27 27 7382, center 31 76 38 3895,
   center 20 49 49 2404, center 49 120 60 1631, center 29 71 71 1179,
   center 67 164 82 892, center 38 93 93 698, center 85 208 104 562,
   center 47 115 115 626, center 56 137 137 1202, center 9 22 11 33164,
   center 23 56 28 6449, center 37 90 45 2697, center 51 124 62 1478,
   center 65 158 79 932, center 79 192 96 641, center 93 226 113 1295,
   center 7 17 17 14481, center 33 80 40 3198, center 26 63 63 1385,
   center 71 172 86 771, center 45 109 109 1177, center 19 46 23 8081,
   center 43 104 52 1905, center 67 162 81 1638, center 12 29 29 5149,
   center 53 128 64 2124, center 29 70 35 4855, center 17 41 41 3578,
   center 39 94 47 2746, center 22 53 53 2174, center 49 118 59 1763,
   center 27 65 65 1459, center 59 142 71 1227, center 32 77 77 1047,
   center 69 166 83 903, center 37 89 89 787, center 79 190 95 692,
   center 42 101 101 614, center 89 214 107 548, center 47 113 113 492,
   center 99 238 119 613, center 109 262 131 610, center 62 149 149 1448,
   center 5 12 6 88016, center 21 50 25 7818, center 37 88 44 2799,
   center 53 126 63 1432, center 69 164 82 869, center 85 202 101 1466,
   center 8 19 19 10974, center 43 102 51 1956, center 35 83 83 1518,
   center 27 64 32 5349, center 19 45 45 2826, center 49 116 58 1746,
   center 30 71 71 1185, center 71 168 84 857, center 41 97 97 648,
   center 93 220 110 508]

private def chunk11 : List Block :=
  [center 52 123 123 1322, center 11 26 13 24173, center 14 33 33 4720,
   center 45 106 53 1976, center 31 73 73 1083, center 79 186 93 683,
   center 48 113 113 1213, center 17 40 20 10634, center 20 47 47 2353,
   center 63 148 74 1019, center 43 101 101 1237, center 23 54 27 5957,
   center 26 61 61 1406, center 81 190 95 1209, center 29 68 34 5145,
   center 35 82 41 3592, center 41 96 48 2650, center 47 110 55 2035,
   center 53 124 62 1612, center 59 138 69 1308, center 65 152 76 1083,
   center 71 166 83 911, center 77 180 90 777, center 83 194 97 671,
   center 89 208 104 585, center 95 222 111 514, center 101 236 118 628,
   center 113 264 132 504, center 125 292 146 1402, center 3 7 7 75504,
   center 19 44 22 10472, center 16 37 37 4052, center 45 104 52 2143,
   center 29 67 67 1324, center 71 164 82 899, center 42 97 97 650,
   center 97 224 112 1433, center 13 30 15 18390, center 33 76 38 3602,
   center 53 122 61 1509, center 73 168 84 827, center 93 214 107 1242,
   center 10 23 23 8136, center 47 108 54 1803, center 37 85 85 1512,
   center 27 62 31 4570, center 61 140 70 1804, center 17 39 39 3954,
   center 41 94 47 2764, center 24 55 55 2040, center 55 126 63 1568,
   center 31 71 71 1242, center 69 158 79 1009, center 38 87 87 835,
   center 83 190 95 703, center 45 103 103 600, center 97 222 111 518,
   center 52 119 119 451, center 111 254 127 546, center 125 286 143 1367,
   center 7 16 8 58546, center 11 25 25 8190, center 37 84 42 3174,
   center 26 59 59 1680]

private def chunk12 : List Block :=
  [center 67 152 76 1039, center 41 93 93 705, center 97 220 110 1396,
   center 15 34 17 14456, center 19 43 43 2838, center 61 138 69 1190,
   center 42 95 95 1408, center 23 52 26 6424, center 27 61 61 1425,
   center 85 192 96 1195, center 31 70 35 4845, center 39 88 44 3133,
   center 47 106 53 2191, center 55 124 62 1619, center 63 142 71 1244,
   center 71 160 80 986, center 79 178 89 801, center 87 196 98 663,
   center 95 214 107 558, center 103 232 116 477, center 111 250 125 563,
   center 127 286 143 1299, center 4 9 9 46714, center 25 56 28 6579,
   center 21 47 47 2553, center 59 132 66 1352, center 38 85 85 836,
   center 93 208 104 1446, center 17 38 19 11660, center 43 96 48 2293,
   center 69 154 77 962, center 95 212 106 1139, center 13 29 29 6866,
   center 35 78 39 3929, center 22 49 49 2543, center 53 118 59 1780,
   center 31 69 69 1315, center 71 158 79 1012, center 40 89 89 802,
   center 89 198 99 651, center 49 109 109 540, center 107 238 119 619,
   center 125 278 139 1294, center 9 20 10 38134, center 14 31 31 5400,
   center 47 104 52 2098, center 33 73 73 1111, center 85 188 94 688,
   center 52 115 115 1189, center 19 42 21 9602, center 24 53 53 1891,
   center 77 170 85 1518, center 29 64 32 5672, center 39 86 43 3250,
   center 49 108 54 2105, center 59 130 65 1474, center 69 152 76 1090,
   center 79 174 87 838, center 89 196 98 665, center 99 218 109 540,
   center 109 240 120 608, center 129 284 142 1201, center 5 11 11 31716,
   center 31 68 34 4511]

private def chunk13 : List Block :=
  [center 26 57 57 1754, center 73 160 80 930, center 47 103 103 1347,
   center 21 46 23 8044, center 53 116 58 1586, center 85 186 93 1274,
   center 16 35 35 4763, center 43 94 47 2733, center 27 59 59 1771,
   center 65 142 71 1241, center 38 83 83 918, center 87 190 95 706,
   center 49 107 107 560, center 109 238 119 616, center 131 286 143 1142,
   center 11 24 12 26790, center 17 37 37 3825, center 57 124 62 1489,
   center 40 87 87 789, center 103 224 112 1144, center 23 50 25 8804,
   center 35 76 38 4057, center 47 102 51 2329, center 59 128 64 1511,
   center 71 154 77 1059, center 83 180 90 783, center 95 206 103 603,
   center 107 232 116 478, center 119 258 129 1285, center 6 13 13 22928,
   center 37 80 40 3284, center 31 67 67 1279, center 87 188 94 1436,
   center 25 54 27 7576, center 19 41 41 3496, center 51 110 55 2009,
   center 32 69 69 1304, center 77 166 83 914, center 45 97 97 676,
   center 103 222 111 520, center 58 125 125 1302, center 13 28 14 19845,
   center 20 43 43 2850, center 67 144 72 1110, center 47 101 101 1248,
   center 27 58 29 6587, center 41 88 44 3045, center 55 118 59 1751,
   center 69 148 74 1137, center 83 178 89 797, center 97 208 104 590,
   center 111 238 119 1358, center 7 15 15 17344, center 43 92 46 2497,
   center 36 77 77 973, center 101 216 108 1094, center 29 62 31 5780,
   center 22 47 47 2675, center 59 126 63 1539, center 37 79 79 1000,
   center 89 190 95 701, center 52 111 111 519, center 119 254 127 1195,
   center 15 32 16 18631]

private def chunk14 : List Block :=
  [center 31 66 33 5113, center 47 100 50 2369, center 63 134 67 1364,
   center 79 168 84 886, center 95 202 101 621, center 111 236 118 1297,
   center 8 17 17 16550, center 33 70 35 4555, center 25 53 53 2112,
   center 67 142 71 1217, center 42 89 89 790, center 101 214 107 555,
   center 59 125 125 1158, center 17 36 18 14799, center 35 74 37 4083,
   center 53 112 56 1895, center 71 150 75 1092, center 89 188 94 710,
   center 107 226 113 1314, center 9 19 19 13311, center 37 78 39 3681,
   center 28 59 59 1710, center 75 158 79 986, center 47 99 99 641,
   center 113 238 119 1187, center 19 40 20 12037, center 39 82 41 3336,
   center 59 124 62 1550, center 79 166 83 894, center 99 208 104 1419,
   center 10 21 21 10938, center 41 86 43 3037, center 31 65 65 1412,
   center 83 174 87 815, center 52 109 109 1294, center 21 44 22 9982,
   center 43 90 45 2777, center 65 136 68 1292, center 87 182 91 745,
   center 109 228 114 1184, center 11 23 23 9147, center 45 94 47 2548,
   center 34 71 71 1186, center 91 190 95 1525, center 23 48 24 8412,
   center 47 98 49 2347, center 71 148 74 1093, center 95 198 99 1406,
   center 12 25 25 7762, center 49 102 51 2168, center 37 77 77 1010,
   center 99 206 103 1300, center 25 52 26 7185, center 51 106 53 2010,
   center 77 160 80 937, center 103 214 107 1206, center 13 27 27 6670,
   center 53 110 55 1868, center 40 83 83 871, center 107 222 111 1121,
   center 27 56 28 6208, center 55 114 57 1740, center 83 172 86 1617,
   center 14 29 29 5793]

private def chunk15 : List Block :=
  [center 57 118 59 1625, center 43 89 89 1511, center 29 60 30 5417,
   center 59 122 61 1521, center 89 184 92 1415, center 15 31 31 5078,
   center 61 126 63 1427, center 46 95 95 1328, center 31 64 32 4769,
   center 63 130 65 1341, center 95 196 98 1249, center 16 33 33 4487,
   center 65 134 67 1263, center 49 101 101 1176, center 33 68 34 4230,
   center 67 138 69 2055, center 17 35 35 3994, center 69 142 71 1942,
   center 35 72 36 3778, center 71 146 73 1838, center 18 37 37 3578,
   center 73 150 75 1742, center 37 76 38 3394, center 75 154 77 1654,
   center 19 39 39 3224, center 77 158 79 1572, center 39 80 40 3066,
   center 79 162 81 1496, center 20 41 41 4105, center 41 84 42 3914,
   center 21 43 43 3736, center 43 88 44 3570, center 22 45 45 3415,
   center 45 92 46 3270, center 23 47 47 3133, center 47 96 48 3006,
   center 24 49 49 2885, center 49 100 50 2772, center 25 51 51 2666,
   center 51 104 52 2565, center 26 53 53 2470, center 53 108 54 2380,
   center 27 55 55 2295, center 55 112 56 2215, center 28 57 57 2138,
   center 57 116 58 2066, center 29 59 59 1997, center 59 120 60 1931,
   center 30 61 61 1869, center 61 124 62 1810, center 31 63 63 1753,
   center 63 128 64 1699, center 32 65 65 1648, center 65 132 66 1598,
   center 33 67 67 1551, center 67 136 68 1506, center 34 69 69 1463,
   center 69 140 70 1422, center 35 71 71 1383, center 71 144 72 1345,
   center 36 73 73 1308, center 73 148 74 1274, center 37 75 75 1240,
   center 75 152 76 1208]

private def chunk16 : List Block :=
  [center 38 77 77 1177, center 77 156 78 1147, center 39 79 79 1118,
   center 79 160 80 1091, center 40 81 81 1064, center 81 164 82 1038,
   center 41 83 83 1014, center 83 168 84 990, center 42 85 85 967,
   center 85 172 86 945, center 43 87 87 923, center 87 176 88 902,
   center 44 89 89 882, center 89 180 90 863, center 45 91 91 844,
   center 91 184 92 826, center 46 93 93 808, center 93 188 94 791,
   center 47 95 95 775, center 95 192 96 759, center 48 97 97 743,
   center 97 196 98 728, center 49 99 99 714, center 99 200 100 700,
   center 50 101 101 686, center 101 204 102 673, center 51 103 103 660,
   center 103 208 104 647, center 52 105 105 635, center 105 212 106 623,
   center 53 107 107 611, center 107 216 108 600, center 54 109 109 589,
   center 109 220 110 579, center 55 111 111 568, center 111 224 112 558,
   center 56 113 113 548, center 113 228 114 539, center 57 115 115 530,
   center 115 232 116 520, center 58 117 117 512, center 117 236 118 503,
   center 59 119 119 495, center 119 240 120 486, center 60 121 121 478,
   center 121 244 122 471, center 61 123 123 463, center 123 248 124 456,
   center 62 125 125 448, center 125 252 126 441, center 63 127 127 434,
   center 127 256 128 428, center 64 129 129 594, center 65 131 131 576,
   center 66 133 133 559, center 67 135 135 542, center 68 137 137 527,
   center 69 139 139 512, center 70 141 141 497, center 71 143 143 483,
   center 72 145 145 470, center 73 147 147 559, center 149 300 150 3842,
   center 1 2 1 3004626]

private def chunk17 : List Block :=
  [center 7 12 6 108527, center 27 46 23 10984, center 47 80 40 4013,
   center 67 114 57 2070, center 87 148 74 1262, center 107 182 91 849,
   center 127 216 108 611, center 147 250 125 1330, center 10 17 17 16316,
   center 53 90 45 2975, center 43 73 73 1224, center 119 202 101 1429,
   center 33 56 28 6330, center 79 134 67 2242, center 23 39 39 4459,
   center 59 100 50 2781, center 36 61 61 1900, center 85 144 72 1380,
   center 49 83 83 1048, center 111 188 94 822, center 62 105 105 663,
   center 137 232 116 545, center 75 127 127 622, center 88 149 149 1274,
   center 13 22 11 34197, center 45 76 38 4074, center 77 130 65 1531,
   center 109 184 92 799, center 141 238 119 1141, center 16 27 27 8369,
   center 51 86 43 3555, center 35 59 59 1962, center 89 150 75 1243,
   center 54 91 91 857, center 127 214 107 627, center 73 123 123 1412,
   center 19 32 16 19800, center 22 37 37 4499, center 69 116 58 1964,
   center 47 79 79 1098, center 119 200 100 701, center 72 121 121 1264,
   center 25 42 21 11696, center 28 47 47 2803, center 87 146 73 1243,
   center 59 99 99 1537, center 31 52 26 7715, center 34 57 57 1913,
   center 105 176 88 1680, center 37 62 31 5468, center 40 67 67 1388,
   center 123 206 103 1232, center 43 72 36 4077, center 46 77 77 1786,
   center 49 82 41 4341, center 55 92 46 3470, center 61 102 51 2837,
   center 67 112 56 2363, center 73 122 61 1998, center 79 132 66 1712,
   center 85 142 71 1483, center 91 152 76 1297, center 97 162 81 1144,
   center 103 172 86 1017]

private def chunk18 : List Block :=
  [center 109 182 91 909, center 115 192 96 818, center 121 202 101 740,
   center 127 212 106 673, center 133 222 111 614, center 139 232 116 563,
   center 145 242 121 518, center 151 252 126 478, center 157 262 131 442,
   center 163 272 136 571, center 175 292 146 1963, center 3 5 5 159292,
   center 23 38 19 13029, center 63 104 52 2251, center 103 170 85 1729,
   center 20 33 33 5990, center 57 94 47 3094, center 37 61 61 1887,
   center 91 150 75 1271, center 54 89 89 914, center 125 206 103 688,
   center 71 117 117 537, center 159 262 131 1388, center 17 28 14 24463,
   center 45 74 37 4473, center 73 120 60 1842, center 101 166 83 1001,
   center 129 212 106 1490, center 14 23 23 9538, center 67 110 55 2051,
   center 53 87 87 1700, center 39 64 32 5047, center 89 146 73 1955,
   center 25 41 41 4206, center 61 100 50 2876, center 36 59 59 2090,
   center 83 136 68 1587, center 47 77 77 1246, center 105 172 86 1005,
   center 58 95 95 827, center 127 208 104 693, center 69 113 113 588,
   center 149 244 122 506, center 80 131 131 603, center 91 149 149 1432,
   center 11 18 9 52039, center 19 31 31 6231, center 65 106 53 2343,
   center 46 75 75 1224, center 119 194 97 751, center 73 119 119 1286,
   center 27 44 22 10056, center 35 57 57 1898, center 113 184 92 1501,
   center 43 70 35 5464, center 59 96 48 3018, center 75 122 61 1913,
   center 91 148 74 1320, center 107 174 87 966, center 123 200 100 737,
   center 139 226 113 581, center 155 252 126 470, center 171 278 139 1327,
   center 8 13 13 25531]

private def chunk19 : List Block :=
  [center 53 86 43 3258, center 45 73 73 1240, center 127 206 103 1371,
   center 37 60 30 6971, center 29 47 47 3047, center 79 128 64 1704,
   center 50 81 81 1088, center 121 196 98 755, center 71 115 115 554,
   center 163 264 132 1256, center 21 34 17 18194, center 47 76 38 4370,
   center 73 118 59 1940, center 99 160 80 1093, center 125 202 101 701,
   center 151 244 122 1274, center 13 21 21 12057, center 57 92 46 2994,
   center 44 71 71 1343, center 119 192 96 760, center 75 121 121 1183,
   center 31 50 25 8573, center 67 108 54 2178, center 103 166 83 984,
   center 139 224 112 1234, center 18 29 29 6407, center 77 124 62 1656,
   center 59 95 95 1481, center 41 66 33 4969, center 87 140 70 1301,
   center 133 214 107 1171, center 23 37 37 3966, center 97 156 78 1787,
   center 51 82 41 4478, center 28 45 45 3733, center 61 98 49 3159,
   center 33 53 53 2708, center 71 114 57 2348, center 38 61 61 2054,
   center 81 130 65 1813, center 43 69 69 1612, center 91 146 73 1442,
   center 48 77 77 1298, center 101 162 81 1174, center 53 85 85 1068,
   center 111 178 89 975, center 58 93 93 894, center 121 194 97 822,
   center 63 101 101 759, center 131 210 105 703, center 68 109 109 652,
   center 141 226 113 607, center 73 117 117 567, center 151 242 121 530,
   center 78 125 125 497, center 161 258 129 467, center 83 133 133 613,
   center 88 141 141 546, center 93 149 149 2172, center 5 8 4 227307,
   center 12 19 19 13183, center 67 106 53 2209, center 55 87 87 1680,
   center 43 68 34 5730]

private def chunk20 : List Block :=
  [center 31 49 49 2898, center 81 128 64 1748, center 50 79 79 1168,
   center 119 188 94 836, center 69 109 109 627, center 157 248 124 488,
   center 88 139 139 1253, center 19 30 15 21400, center 26 41 41 3706,
   center 85 134 67 1505, center 59 93 93 814, center 151 238 119 1203,
   center 33 52 26 7571, center 40 63 63 1593, center 127 200 100 1310,
   center 47 74 37 5111, center 61 96 48 3120, center 75 118 59 2102,
   center 89 140 70 1512, center 103 162 81 1140, center 117 184 92 890,
   center 131 206 103 714, center 145 228 114 586, center 159 250 125 665,
   center 187 294 147 1349, center 7 11 11 40628, center 37 58 29 7461,
   center 30 47 47 3075, center 83 130 65 1673, center 53 83 83 1051,
   center 129 202 101 721, center 76 119 119 1451, center 23 36 18 15965,
   center 55 86 43 3439, center 87 136 68 1479, center 119 186 93 821,
   center 151 236 118 1248, center 16 25 25 8478, center 73 114 57 1971,
   center 57 89 89 1685, center 41 64 32 5247, center 91 142 71 2142,
   center 25 39 39 4847, center 59 92 46 3526, center 34 53 53 2680,
   center 77 120 60 2105, center 43 67 67 1698, center 95 148 74 1398,
   center 52 81 81 1171, center 113 176 88 995, center 61 95 95 856,
   center 131 204 102 745, center 70 109 109 653, center 149 232 116 578,
   center 79 123 123 515, center 167 260 130 637, center 185 288 144 1753,
   center 9 14 7 88472, center 31 48 24 10676, center 53 82 41 4021,
   center 75 116 58 2102, center 97 150 75 1290, center 119 184 92 872,
   center 141 218 109 629]

private def chunk21 : List Block :=
  [center 163 252 126 1379, center 11 17 17 17305, center 57 88 44 3272,
   center 46 71 71 1359, center 127 196 98 742, center 81 125 125 1108,
   center 35 54 27 7173, center 83 128 64 1565, center 131 202 101 1304,
   center 24 37 37 5220, center 61 94 47 3311, center 37 57 57 2287,
   center 87 134 67 1674, center 50 77 77 1278, center 113 174 87 1008,
   center 63 97 97 815, center 139 214 107 673, center 76 117 117 565,
   center 165 254 127 656, center 191 294 147 1430, center 13 20 10 44407,
   center 43 66 33 5690, center 73 112 56 2167, center 103 158 79 1138,
   center 133 204 102 701, center 163 250 125 1204, center 15 23 23 9532,
   center 77 118 59 1828, center 62 95 95 1454, center 47 72 36 5344,
   center 32 49 49 2992, center 81 124 62 1911, center 49 75 75 1326,
   center 115 176 88 974, center 66 101 101 745, center 149 228 114 589,
   center 83 127 127 477, center 183 280 140 1353, center 17 26 13 26628,
   center 55 84 42 3528, center 93 142 71 1352, center 131 200 100 1502,
   center 19 29 29 7727, center 59 90 45 3434, center 40 61 61 1937,
   center 101 154 77 1242, center 61 93 93 864, center 143 218 109 636,
   center 82 125 125 1448, center 21 32 16 21402, center 23 35 35 5328,
   center 71 108 54 2391, center 48 73 73 1355, center 121 184 92 872,
   center 73 111 111 608, center 171 260 130 1255, center 25 38 19 15298,
   center 27 41 41 3894, center 83 126 63 1760, center 56 85 85 1001,
   center 141 214 107 645, center 85 129 129 1181, center 29 44 22 11478,
   center 31 47 47 2970]

private def chunk22 : List Block :=
  [center 95 144 72 1349, center 64 97 97 769, center 161 244 122 1205,
   center 33 50 25 8928, center 35 53 53 2340, center 107 162 81 1067,
   center 72 109 109 1349, center 37 56 28 7143, center 39 59 59 1891,
   center 119 180 90 865, center 80 121 121 1097, center 41 62 31 5844,
   center 43 65 65 1559, center 131 198 99 1416, center 45 68 34 4870,
   center 47 71 71 1308, center 143 216 108 1191, center 49 74 37 4120,
   center 51 77 77 1904, center 53 80 40 3531, center 55 83 83 1641,
   center 57 86 43 4257, center 61 92 46 3728, center 65 98 49 3292,
   center 69 104 52 2929, center 73 110 55 2622, center 77 116 58 2361,
   center 81 122 61 2137, center 85 128 64 1944, center 89 134 67 1776,
   center 93 140 70 1628, center 97 146 73 1499, center 101 152 76 1384,
   center 105 158 79 1282, center 109 164 82 1190, center 113 170 85 1109,
   center 117 176 88 1035, center 121 182 91 968, center 125 188 94 908,
   center 129 194 97 853, center 133 200 100 803, center 137 206 103 757,
   center 141 212 106 715, center 145 218 109 677, center 149 224 112 641,
   center 153 230 115 608, center 157 236 118 578, center 161 242 121 550,
   center 165 248 124 524, center 169 254 127 499, center 173 260 130 477,
   center 177 266 133 456, center 181 272 136 610, center 189 284 142 560,
   center 197 296 148 2617, center 2 3 3 421831, center 19 28 14 25189,
   center 53 78 39 4230, center 87 128 64 1706, center 121 178 89 919,
   center 155 228 114 1354, center 17 25 25 8447, center 83 122 61 1757,
   center 66 97 97 1439]

private def chunk23 : List Block :=
  [center 49 72 36 5571, center 32 47 47 3362, center 79 116 58 2249,
   center 47 69 69 1609, center 109 160 80 1209, center 62 91 91 941,
   center 139 204 102 753, center 77 113 113 617, center 169 248 124 514,
   center 92 135 135 435, center 199 292 146 1411, center 15 22 11 41345,
   center 41 60 30 7187, center 67 98 49 2923, center 93 136 68 1581,
   center 119 174 87 989, center 145 212 106 677, center 171 250 125 1357,
   center 13 19 19 14729, center 63 92 46 3104, center 50 73 73 1326,
   center 137 200 100 734, center 87 127 127 1112, center 37 54 27 7493,
   center 85 124 62 1722, center 133 194 97 1465, center 24 35 35 4528,
   center 107 156 78 1833, center 59 86 43 4113, center 35 51 51 2961,
   center 81 118 59 2233, center 46 67 67 1744, center 103 150 75 1400,
   center 57 83 83 1148, center 125 182 91 959, center 68 99 99 813,
   center 147 214 107 698, center 79 115 115 605, center 169 246 123 530,
   center 90 131 131 644, center 101 147 147 1644, center 11 16 8 68099,
   center 20 29 29 7521, center 69 100 50 2788, center 49 71 71 1447,
   center 127 184 92 885, center 78 113 113 597, center 185 268 134 1168,
   center 29 42 21 11644, center 38 55 55 2160, center 123 178 89 1698,
   center 47 68 34 6117, center 65 94 47 3331, center 83 120 60 2094,
   center 101 146 73 1438, center 119 172 86 1048, center 137 198 99 797,
   center 155 224 112 627, center 173 250 125 506, center 191 276 138 1423,
   center 9 13 13 26769, center 61 88 44 3294, center 52 75 75 1245,
   center 147 212 106 1370]

private def chunk24 : List Block :=
  [center 43 62 31 6893, center 34 49 49 2967, center 93 134 67 1647,
   center 59 85 85 1047, center 143 206 103 724, center 84 121 121 530,
   center 193 278 139 1198, center 25 36 18 17046, center 57 82 41 3970,
   center 89 128 64 1746, center 121 174 87 979, center 153 220 110 626,
   center 185 266 133 1133, center 16 23 23 10589, center 71 102 51 2577,
   center 55 79 79 1148, center 149 214 107 1424, center 39 56 28 7212,
   center 85 122 61 1807, center 131 188 94 1594, center 23 33 33 5226,
   center 99 142 71 1336, center 76 109 109 1190, center 53 76 38 3961,
   center 113 162 81 1747, center 30 43 43 4276, center 67 96 48 3450,
   center 37 53 53 2843, center 81 116 58 2383, center 44 63 63 2026,
   center 95 136 68 1744, center 51 73 73 1517, center 109 156 78 1331,
   center 58 83 83 1178, center 123 176 88 1050, center 65 93 93 941,
   center 137 196 98 849, center 72 103 103 769, center 151 216 108 700,
   center 79 113 113 640, center 165 236 118 588, center 86 123 123 541,
   center 179 256 128 500, center 93 133 133 464, center 193 276 138 599,
   center 207 296 148 2077, center 7 10 5 159803, center 31 44 22 13028,
   center 55 78 39 4607, center 79 112 56 2345, center 103 146 73 1419,
   center 127 180 90 951, center 151 214 107 681, center 175 248 124 512,
   center 199 282 141 1216, center 12 17 17 17677, center 65 92 46 3111,
   center 53 75 75 1269, center 147 208 104 1471, center 41 58 29 6435,
   center 99 140 70 2242, center 29 41 41 4400, center 75 106 53 2704,
   center 46 65 65 1829]

private def chunk25 : List Block :=
  [center 109 154 77 1319, center 63 89 89 997, center 143 202 101 779,
   center 80 113 113 626, center 177 250 125 697, center 211 298 149 1335,
   center 17 24 12 36380, center 22 31 31 6903, center 71 100 50 2869,
   center 49 69 69 1567, center 125 176 88 986, center 76 107 107 678,
   center 179 252 126 1367, center 27 38 19 15175, center 32 45 45 3315,
   center 101 142 71 1431, center 69 97 97 796, center 175 246 123 1212,
   center 37 52 26 8284, center 42 59 59 1941, center 131 184 92 1664,
   center 47 66 33 5210, center 52 73 73 2139, center 57 80 40 4867,
   center 67 94 47 3565, center 77 108 54 2724, center 87 122 61 2149,
   center 97 136 68 1739, center 107 150 75 1436, center 117 164 82 1205,
   center 127 178 89 1026, center 137 192 96 884, center 147 206 103 770,
   center 157 220 110 676, center 167 234 117 599, center 177 248 124 534,
   center 187 262 131 479, center 197 276 138 432, center 207 290 145 1829,
   center 5 7 7 95256, center 33 46 23 9753, center 89 124 62 1726,
   center 145 202 101 1336, center 28 39 39 4691, center 79 110 55 2465,
   center 51 71 71 1518, center 125 174 87 1029, center 74 103 103 743,
   center 171 238 119 561, center 97 135 135 1351, center 23 32 16 20693,
   center 59 82 41 3977, center 95 132 66 1658, center 131 182 91 907,
   center 167 232 116 1358, center 18 25 25 8838, center 85 118 59 1942,
   center 67 93 93 1623, center 49 68 34 4879, center 111 154 77 1916,
   center 31 43 43 4176, center 75 104 52 2899, center 44 61 61 2130,
   center 101 140 70 1631]

private def chunk26 : List Block :=
  [center 57 79 79 1289, center 127 176 88 1044, center 70 97 97 863,
   center 153 212 106 725, center 83 115 115 618, center 179 248 124 533,
   center 96 133 133 464, center 205 284 142 1673, center 13 18 9 58487,
   center 21 29 29 7785, center 71 98 49 2987, center 50 69 69 1574,
   center 129 178 89 971, center 79 109 109 658, center 187 258 129 1299,
   center 29 40 20 13332, center 37 51 51 2582, center 119 164 82 1079,
   center 82 113 113 1273, center 45 62 31 5777, center 53 73 73 2108,
   center 61 84 42 4300, center 77 106 53 2761, center 93 128 64 1922,
   center 109 150 75 1415, center 125 172 86 1085, center 141 194 97 858,
   center 157 216 108 696, center 173 238 119 576, center 189 260 130 484,
   center 205 282 141 1535, center 8 11 11 39529, center 51 70 35 5367,
   center 43 59 59 2067, center 121 166 83 1091, center 78 107 107 673,
   center 191 262 131 1162, center 35 48 24 9299, center 89 122 61 1811,
   center 143 196 98 1447, center 27 37 37 5368, center 73 100 50 3044,
   center 46 63 63 1960, center 111 152 76 1367, center 65 89 89 1007,
   center 149 204 102 773, center 84 115 115 612, center 187 256 128 497,
   center 103 141 141 1415, center 19 26 13 28491, center 30 41 41 3922,
   center 101 138 69 1515, center 71 97 97 801, center 183 250 125 1156,
   center 41 56 28 8808, center 63 86 43 3985, center 85 116 58 2268,
   center 107 146 73 1463, center 129 176 88 1021, center 151 206 103 753,
   center 173 236 118 579, center 195 266 133 1441, center 11 15 15 21506,
   center 69 94 47 2991]

private def chunk27 : List Block :=
  [center 58 79 79 1158, center 163 222 111 1295, center 47 64 32 6763,
   center 36 49 49 3076, center 97 132 66 1754, center 61 83 83 1133,
   center 147 200 100 792, center 86 117 117 585, center 197 268 134 1340,
   center 25 34 17 20395, center 53 72 36 5356, center 81 110 55 2445,
   center 109 148 74 1397, center 137 186 93 904, center 165 224 112 632,
   center 193 262 131 1313, center 14 19 19 16391, center 59 80 40 4346,
   center 45 61 61 1990, center 121 164 82 1139, center 76 103 103 737,
   center 183 248 124 1357, center 31 42 21 13461, center 65 88 44 3597,
   center 99 134 67 1652, center 133 180 90 947, center 167 226 113 613,
   center 201 272 136 1130, center 17 23 23 11251, center 71 96 48 3026,
   center 54 73 73 1392, center 145 196 98 799, center 91 123 123 1261,
   center 37 50 25 9544, center 77 104 52 2581, center 117 158 79 1190,
   center 157 212 106 1517, center 20 27 27 8198, center 83 112 56 2228,
   center 63 85 85 1028, center 169 228 114 1313, center 43 58 29 7118,
   center 89 120 60 1942, center 135 182 91 898, center 181 244 122 1148,
   center 23 31 31 6238, center 95 128 64 1708, center 72 97 97 1569,
   center 49 66 33 5512, center 101 136 68 1514, center 153 206 103 1393,
   center 26 35 35 4905, center 107 144 72 1351, center 81 109 109 1245,
   center 55 74 37 4394, center 113 152 76 2083, center 29 39 39 3958,
   center 119 160 80 1882, center 61 82 41 3584, center 125 168 84 1708,
   center 32 43 43 3261, center 131 176 88 1558, center 67 90 45 4169,
   center 35 47 47 3826]

private def chunk28 : List Block :=
  [center 73 98 49 3523, center 38 51 51 3255, center 79 106 53 3017,
   center 41 55 55 2803, center 85 114 57 2612, center 44 59 59 2439,
   center 91 122 61 2283, center 47 63 63 2142, center 97 130 65 2013,
   center 50 67 67 1896, center 103 138 69 1788, center 53 71 71 1690,
   center 109 146 73 1599, center 56 75 75 1516, center 115 154 77 1438,
   center 59 79 79 1367, center 121 162 81 1301, center 62 83 83 1239,
   center 127 170 85 1182, center 65 87 87 1129, center 133 178 89 1079,
   center 68 91 91 1032, center 139 186 93 988, center 71 95 95 947,
   center 145 194 97 909, center 74 99 99 873, center 151 202 101 839,
   center 77 103 103 807, center 157 210 105 776, center 80 107 107 748,
   center 163 218 109 721, center 83 111 111 695, center 169 226 113 671,
   center 86 115 115 648, center 175 234 117 626, center 89 119 119 605,
   center 181 242 121 585, center 92 123 123 567, center 187 250 125 549,
   center 95 127 127 532, center 193 258 129 515, center 98 131 131 500,
   center 199 266 133 485, center 101 135 135 471, center 205 274 137 457,
   center 104 139 139 444, center 211 282 141 606, center 217 290 145 573,
   center 223 298 149 3365, center 3 4 2 930153, center 17 22 11 43296,
   center 24 31 31 7139, center 79 102 51 2867, center 55 71 71 1542,
   center 141 182 91 962, center 86 111 111 657, center 203 262 131 1312,
   center 31 40 20 14063, center 38 49 49 2907, center 121 156 78 1235,
   center 83 107 107 1477, center 45 58 29 6891, center 52 67 67 1567,
   center 163 210 105 1328]

private def chunk29 : List Block :=
  [center 59 76 38 5486, center 73 94 47 3654, center 87 112 56 2608,
   center 101 130 65 1955, center 115 148 74 1519, center 129 166 83 1215,
   center 143 184 92 994, center 157 202 101 828, center 171 220 110 700,
   center 185 238 119 600, center 199 256 128 520, center 213 274 137 455,
   center 227 292 146 1666, center 7 9 9 56047, center 53 68 34 5797,
   center 46 59 59 2125, center 131 168 84 1098, center 85 109 109 670,
   center 209 268 134 1138, center 39 50 25 8697, center 103 132 66 1592,
   center 167 214 107 1246, center 32 41 41 4457, center 89 114 57 2403,
   center 57 73 73 1501, center 139 178 89 1027, center 82 105 105 746,
   center 189 242 121 567, center 107 137 137 1377, center 25 32 16 22120,
   center 61 78 39 4611, center 97 124 62 1965, center 133 170 85 1086,
   center 169 216 108 688, center 205 262 131 1230, center 18 23 23 11017,
   center 83 106 53 2517, center 65 83 83 1100, center 177 226 113 1345,
   center 47 60 30 6580, center 105 134 67 1582, center 163 208 104 1372,
   center 29 37 37 4370, center 127 162 81 1831, center 69 88 44 4248,
   center 40 51 51 3193, center 91 116 58 2487, center 51 65 65 1992,
   center 113 144 72 1631, center 62 79 79 1360, center 135 172 86 1151,
   center 73 93 93 987, center 157 200 100 856, center 84 107 107 749,
   center 179 228 114 661, center 95 121 121 588, center 201 256 128 526,
   center 106 135 135 654, center 117 149 149 1841, center 11 14 7 93945,
   center 41 52 26 9985, center 71 90 45 3678, center 101 128 64 1904,
   center 131 166 83 1163]

private def chunk30 : List Block :=
  [center 161 204 102 783, center 191 242 121 564, center 221 280 140 1230,
   center 15 19 19 15174, center 79 100 50 2793, center 64 81 81 1152,
   center 177 224 112 1347, center 49 62 31 5987, center 117 148 74 2130,
   center 34 43 43 4252, center 87 110 55 2663, center 53 67 67 1824,
   center 125 158 79 1327, center 72 91 91 1009, center 163 206 103 793,
   center 91 115 115 640, center 201 254 127 527, center 110 139 139 1567,
   center 19 24 12 33438, center 65 82 41 4053, center 111 140 70 1528,
   center 157 198 99 799, center 203 256 128 1141, center 23 29 29 8408,
   center 73 92 46 3597, center 50 63 63 1991, center 127 160 80 1264,
   center 77 97 97 873, center 181 228 114 639, center 104 131 131 1441,
   center 27 34 17 20362, center 31 39 39 4687, center 97 122 61 2054,
   center 66 83 83 1150, center 167 210 105 735, center 101 127 127 1328,
   center 35 44 22 12349, center 39 49 49 2983, center 121 152 76 1326,
   center 82 103 103 748, center 207 260 130 1158, center 43 54 27 8281,
   center 47 59 59 2064, center 145 182 91 927, center 98 123 123 1156,
   center 51 64 32 5937, center 55 69 69 1513, center 169 212 106 1345,
   center 59 74 37 4463, center 63 79 79 1962, center 67 84 42 4786,
   center 75 94 47 3844, center 83 104 52 3155, center 91 114 57 2636,
   center 99 124 62 2236, center 107 134 67 1920, center 115 144 72 1667,
   center 123 154 77 1460, center 131 164 82 1290, center 139 174 87 1148,
   center 147 184 92 1028, center 155 194 97 926, center 163 204 102 838,
   center 171 214 107 763]

private def chunk31 : List Block :=
  [center 179 224 112 697, center 187 234 117 639, center 195 244 122 588,
   center 203 254 127 543, center 211 264 132 503, center 219 274 137 467,
   center 227 284 142 435, center 235 294 147 2243, center 4 5 5 167038,
   center 37 46 23 12700, center 33 41 41 4449, center 95 118 59 2256,
   center 62 77 77 1362, center 153 190 95 911, center 91 113 113 652,
   center 211 262 131 1410, center 29 36 18 16792, center 79 98 49 2926,
   center 129 160 80 1191, center 179 222 111 1379, center 25 31 31 7844,
   center 71 88 44 4076, center 46 57 57 2495, center 113 140 70 1683,
   center 67 83 83 1212, center 155 192 96 914, center 88 109 109 714,
   center 197 244 122 573, center 109 135 135 470, center 239 296 148 1384,
   center 21 26 13 32894, center 55 68 34 6117, center 89 110 55 2529,
   center 123 152 76 1378, center 157 194 97 866, center 191 236 118 595,
   center 225 278 139 1198, center 17 21 21 13224, center 81 100 50 2864,
   center 64 79 79 1233, center 175 216 108 1489, center 47 58 29 7095,
   center 107 132 66 1654, center 167 206 103 1416, center 30 37 37 4418,
   center 133 164 82 1807, center 73 90 45 4098, center 43 53 53 2989,
   center 99 122 61 2276, center 56 69 69 1791, center 125 154 77 1446,
   center 69 85 85 1192, center 151 186 93 999, center 82 101 101 850,
   center 177 218 109 732, center 95 117 117 636, center 203 250 125 559,
   center 108 133 133 494, center 229 282 141 440, center 121 149 149 1751,
   center 13 16 8 76719, center 22 27 27 9487, center 75 92 46 3589,
   center 53 65 65 1880]

private def chunk32 : List Block :=
  [center 137 168 84 1155, center 84 103 103 782, center 199 244 122 564,
   center 115 141 141 1237, center 31 38 19 15582, center 40 49 49 2963,
   center 129 158 79 1232, center 89 109 109 1449, center 49 60 30 6527,
   center 58 71 71 1427, center 183 224 112 1190, center 67 82 41 4775,
   center 85 104 52 3037, center 103 126 63 2101, center 121 148 74 1540,
   center 139 170 85 1177, center 157 192 96 929, center 175 214 107 752,
   center 193 236 118 621, center 211 258 129 521, center 229 280 140 1646,
   center 9 11 11 41338, center 59 72 36 5366, center 50 61 61 2049,
   center 141 172 86 1077, center 91 111 111 663, center 223 272 136 1141,
   center 41 50 25 9056, center 105 128 64 1743, center 169 206 103 1387,
   center 32 39 39 5109, center 87 106 53 2868, center 55 67 67 1835,
   center 133 162 81 1275, center 78 95 95 937, center 179 218 109 717,
   center 101 123 123 567, center 225 274 137 1510, center 23 28 14 25798,
   center 37 45 45 3445, center 125 152 76 1323, center 88 107 107 1471,
   center 51 62 31 7585, center 79 96 48 3383, center 107 130 65 1911,
   center 135 164 82 1228, center 163 198 99 855, center 191 232 116 629,
   center 219 266 133 1434, center 14 17 17 21289, center 61 74 37 5343,
   center 47 57 57 2404, center 127 154 77 1364, center 80 97 97 878,
   center 193 234 117 613, center 113 137 137 1266, center 33 40 20 15489,
   center 71 86 43 3966, center 109 132 66 1796, center 147 178 89 1022,
   center 185 224 112 659, center 223 270 135 1208, center 19 23 23 11772,
   center 81 98 49 3060]

private def chunk33 : List Block :=
  [center 62 75 75 1392, center 167 202 101 794, center 105 127 127 1246,
   center 43 52 26 9249, center 91 110 55 2433, center 139 168 84 1111,
   center 187 226 113 1406, center 24 29 29 7459, center 101 122 61 1980,
   center 77 93 93 907, center 207 250 125 1151, center 53 64 32 6142,
   center 111 134 67 1643, center 169 204 102 1493, center 29 35 35 5145,
   center 121 146 73 1385, center 92 111 111 1262, center 63 76 38 4373,
   center 131 158 79 2025, center 34 41 41 3762, center 141 170 85 1752,
   center 73 88 44 4552, center 39 47 47 3998, center 83 100 50 3539,
   center 44 53 53 3155, center 93 112 56 2831, center 49 59 59 2553,
   center 103 124 62 2315, center 54 65 65 2109, center 113 136 68 1929,
   center 59 71 71 1771, center 123 148 74 1632, center 64 77 77 1508,
   center 133 160 80 1398, center 69 83 83 1300, center 143 172 86 1211,
   center 74 89 89 1132, center 153 184 92 1060, center 79 95 95 994,
   center 163 196 98 935, center 84 101 101 881, center 173 208 104 831,
   center 89 107 107 785, center 183 220 110 743, center 94 113 113 704,
   center 193 232 116 669, center 99 119 119 636, center 203 244 122 605,
   center 104 125 125 576, center 213 256 128 550, center 109 131 131 525,
   center 223 268 134 502, center 114 137 137 480, center 233 280 140 460,
   center 119 143 143 618, center 124 149 149 2896, center 5 6 3 489124,
   center 11 13 13 32718, center 61 72 36 5548, center 50 59 59 2243,
   center 139 164 82 1209, center 89 105 105 756, center 217 256 128 1325,
   center 39 46 23 11156]

private def chunk34 : List Block :=
  [center 95 112 56 2329, center 151 178 89 993, center 207 244 122 1189,
   center 28 33 33 5574, center 129 152 76 2120, center 73 86 43 4488,
   center 45 53 53 3008, center 107 126 63 2156, center 62 73 73 1621,
   center 141 166 83 1263, center 79 93 93 1012, center 175 206 103 829,
   center 96 113 113 691, center 209 246 123 585, center 113 133 133 502,
   center 243 286 143 1704, center 17 20 10 47949, center 63 74 37 5124,
   center 109 128 64 1889, center 155 182 91 978, center 201 236 118 1385,
   center 23 27 27 9918, center 75 88 44 4050, center 52 61 61 2194,
   center 133 156 78 1375, center 81 95 95 942, center 191 224 112 685,
   center 110 129 129 521, center 249 292 146 1269, center 29 34 17 20581,
   center 35 41 41 4365, center 111 130 65 1869, center 76 89 89 1035,
   center 193 226 113 657, center 117 137 137 1176, center 41 48 24 10600,
   center 47 55 55 2443, center 147 172 86 1071, center 100 117 117 1312,
   center 53 62 31 6449, center 59 69 69 1559, center 183 214 107 1355,
   center 65 76 38 4333, center 71 83 83 1823, center 77 90 45 4249,
   center 89 104 52 3211, center 101 118 59 2512, center 113 132 66 2019,
   center 125 146 73 1658, center 137 160 80 1386, center 149 174 87 1176,
   center 161 188 94 1010, center 173 202 101 877, center 185 216 108 768,
   center 197 230 115 679, center 209 244 122 604, center 221 258 129 541,
   center 233 272 136 488, center 245 286 143 441, center 257 300 150 1904,
   center 6 7 7 100062, center 43 50 25 11315, center 37 43 43 4212,
   center 105 122 61 2190]

private def chunk35 : List Block :=
  [center 68 79 79 1341, center 167 194 97 905, center 99 115 115 652,
   center 229 266 133 1425, center 31 36 18 17727, center 81 94 47 3304,
   center 131 152 76 1367, center 181 210 105 745, center 231 268 134 1111,
   center 25 29 29 7157, center 119 138 69 1551, center 94 109 109 1290,
   center 69 80 40 5140, center 44 51 51 3238, center 107 124 62 2227,
   center 63 73 73 1625, center 145 168 84 1238, center 82 95 95 974,
   center 183 212 106 787, center 101 117 117 648, center 221 256 128 544,
   center 120 139 139 462, center 259 300 150 1525, center 19 22 11 41891,
   center 32 37 37 5206, center 109 126 63 1971, center 77 89 89 1033,
   center 199 230 115 1479, center 45 52 26 8573, center 58 67 67 1632,
   center 187 216 108 1294, center 71 82 41 4736, center 97 112 56 2635,
   center 123 142 71 1677, center 149 172 86 1161, center 175 202 101 851,
   center 201 232 116 650, center 227 262 131 513, center 253 292 146 1362,
   center 13 15 15 22896, center 85 98 49 2980, center 72 83 83 1138,
   center 203 234 117 1262, center 59 68 34 6454, center 46 53 53 2845,
   center 125 144 72 1598, center 79 91 91 1023, center 191 220 110 711,
   center 112 129 129 522, center 257 296 148 1187, center 33 38 19 17365,
   center 73 84 42 4248, center 113 130 65 1896, center 153 176 88 1072,
   center 193 222 111 688, center 233 268 134 1253, center 20 23 23 11957,
   center 87 100 50 3006, center 67 77 77 1353, center 181 208 104 768,
   center 114 131 131 1197, center 47 54 27 8732, center 101 116 58 2239,
   center 155 178 89 1014]

private def chunk36 : List Block :=
  [center 209 240 120 1275, center 27 31 31 6656, center 115 132 66 1732,
   center 88 101 101 1554, center 61 70 35 5241, center 129 148 74 1379,
   center 197 226 113 1244, center 34 39 39 4233, center 143 164 82 1917,
   center 75 86 43 3491, center 157 180 90 1595, center 41 47 47 4059,
   center 89 102 51 3458, center 48 55 55 2981, center 103 118 59 2597,
   center 55 63 63 2282, center 117 134 67 2022, center 62 71 71 1803,
   center 131 150 75 1618, center 69 79 79 1460, center 145 166 83 1325,
   center 76 87 87 1207, center 159 182 91 1104, center 83 95 95 1014,
   center 173 198 99 935, center 90 103 103 864, center 187 214 107 801,
   center 97 111 111 745, center 201 230 115 694, center 104 119 119 649,
   center 215 246 123 608, center 111 127 127 570, center 229 262 131 536,
   center 118 135 135 505, center 243 278 139 477, center 125 143 143 450,
   center 257 294 147 2623, center 7 8 4 284184, center 15 17 17 19551,
   center 83 94 47 3323, center 68 77 77 1344, center 189 214 107 1550,
   center 53 60 30 6694, center 129 146 73 2298, center 38 43 43 4455,
   center 99 112 56 2700, center 61 69 69 1811, center 145 164 82 1299,
   center 84 95 95 977, center 191 216 108 761, center 107 121 121 610,
   center 237 268 134 500, center 130 147 147 1463, center 23 26 13 33928,
   center 31 35 35 6020, center 101 114 57 2460, center 70 79 79 1333,
   center 179 202 101 836, center 109 123 123 573, center 257 290 145 1149,
   center 39 44 22 12533, center 47 53 53 2663, center 149 168 84 1140,
   center 102 115 115 1371]

private def chunk37 : List Block :=
  [center 55 62 31 6476, center 63 71 71 1494, center 197 222 111 1273,
   center 71 80 40 5320, center 87 98 49 3607, center 103 116 58 2606,
   center 119 134 67 1971, center 135 152 76 1542, center 151 170 85 1240,
   center 167 188 94 1019, center 183 206 103 851, center 199 224 112 722,
   center 215 242 121 621, center 231 260 130 539, center 247 278 139 472,
   center 263 296 148 1745, center 8 9 9 61758, center 57 64 32 7030,
   center 49 55 55 2620, center 139 156 78 1363, center 90 101 101 835,
   center 221 248 124 1425, center 41 46 23 11050, center 107 120 60 2062,
   center 173 194 97 1625, center 33 37 37 5876, center 91 102 51 3216,
   center 58 65 65 2028, center 141 158 79 1395, center 83 93 93 1018,
   center 191 214 107 775, center 108 121 121 610, center 241 270 135 493,
   center 133 149 149 1388, center 25 28 14 26317, center 42 47 47 3280,
   center 143 160 80 1242, center 101 113 113 1370, center 59 66 33 6916,
   center 93 104 52 2993, center 127 142 71 1666, center 161 180 90 1060,
   center 195 218 109 734, center 229 256 128 538, center 263 294 147 1217,
   center 17 19 19 17420, center 77 86 43 4099, center 60 67 67 1808,
   center 163 182 91 1016, center 103 115 115 650, center 249 278 139 1178,
   center 43 48 24 11058, center 95 106 53 2709, center 147 164 82 1210,
   center 199 222 111 1503, center 26 29 29 7639, center 113 126 63 1922,
   center 87 97 97 1700, center 61 68 34 5591, center 131 146 73 1435,
   center 201 224 112 1279, center 35 39 39 4269, center 149 166 83 1888,
   center 79 88 44 4637]

private def chunk38 : List Block :=
  [center 44 49 49 3759, center 97 108 54 3109, center 53 59 59 2614,
   center 115 128 64 2228, center 62 69 69 1922, center 133 148 74 1675,
   center 71 79 79 1473, center 151 168 84 1305, center 80 89 89 1164,
   center 169 188 94 1045, center 89 99 99 943, center 187 208 104 856,
   center 98 109 109 780, center 205 228 114 714, center 107 119 119 655,
   center 223 248 124 604, center 116 129 129 559, center 241 268 134 518,
   center 125 139 139 482, center 259 288 144 449, center 134 149 149 2332,
   center 9 10 5 185408, center 19 21 21 12979, center 105 116 58 2209,
   center 86 95 95 1689, center 67 74 37 5807, center 48 53 53 2969,
   center 125 138 69 1801, center 77 85 85 1208, center 183 202 101 866,
   center 106 117 117 652, center 241 266 133 508, center 135 149 149 1308,
   center 29 32 16 22688, center 39 43 43 4037, center 127 140 70 1651,
   center 88 97 97 895, center 225 248 124 1327, center 49 54 27 8422,
   center 59 65 65 1791, center 187 206 103 1478, center 69 76 38 5811,
   center 89 98 49 3587, center 109 120 60 2433, center 129 142 71 1759,
   center 149 164 82 1331, center 169 186 93 1042, center 189 208 104 838,
   center 209 230 115 688, center 229 252 126 575, center 249 274 137 488,
   center 269 296 148 1596, center 10 11 11 41862, center 71 78 39 4785,
   center 61 67 67 1785, center 173 190 95 929, center 112 123 123 1322,
   center 51 56 28 9602, center 41 45 45 4015, center 113 124 62 2200,
   center 72 79 79 1387, center 175 192 96 954, center 103 113 113 697,
   center 237 260 130 531]

private def chunk39 : List Block :=
  [center 134 147 147 1299, center 31 34 17 21543, center 73 80 40 4757,
   center 115 126 63 2060, center 157 172 86 1147, center 199 218 109 730,
   center 241 264 132 1313, center 21 23 23 12014, center 95 104 52 2832,
   center 74 81 81 1250, center 201 220 110 1538, center 53 58 29 7651,
   center 117 128 64 1876, center 181 198 99 1640, center 32 35 35 5297,
   center 139 152 76 1334, center 107 117 117 1180, center 75 82 41 3883,
   center 161 176 88 1690, center 43 47 47 4077, center 97 106 53 3227,
   center 54 59 59 2618, center 119 130 65 2166, center 65 71 71 1822,
   center 141 154 77 1554, center 76 83 83 1341, center 163 178 89 1169,
   center 87 95 95 1028, center 185 202 101 911, center 98 107 107 813,
   center 207 226 113 730, center 109 119 119 659, center 229 250 125 598,
   center 120 131 131 545, center 251 274 137 499, center 131 143 143 458,
   center 273 298 149 2148, center 11 12 6 130407, center 23 25 25 11569,
   center 81 88 44 4141, center 58 63 63 2119, center 151 164 82 1285,
   center 93 101 101 863, center 221 240 120 619, center 128 139 139 1343,
   center 35 38 19 16228, center 47 51 51 2893, center 153 166 83 1183,
   center 106 115 115 1376, center 59 64 32 6044, center 71 77 77 2118,
   center 83 90 45 4177, center 107 116 58 2580, center 131 142 71 1751,
   center 155 168 84 1266, center 179 194 97 958, center 203 220 110 750,
   center 227 246 123 603, center 251 272 136 496, center 275 298 149 1464,
   center 12 13 13 35693, center 61 66 33 6966, center 49 53 53 2916,
   center 135 146 73 1598]

private def chunk40 : List Block :=
  [center 86 93 93 1008, center 209 226 113 694, center 123 133 133 1402,
   center 37 40 20 15686, center 87 94 47 3470, center 137 148 74 1503,
   center 187 202 101 837, center 237 256 128 1278, center 25 27 27 8782,
   center 113 122 61 2072, center 88 95 95 915, center 239 258 129 1126,
   center 63 68 34 5606, center 139 150 75 1376, center 215 232 116 1203,
   center 38 41 41 5293, center 89 96 48 3904, center 51 55 55 2998,
   center 115 124 62 2374, center 64 69 69 1927, center 141 152 76 1595,
   center 77 83 83 1342, center 167 180 90 1145, center 90 97 97 988,
   center 193 208 104 862, center 103 111 111 758, center 219 236 118 672,
   center 116 125 125 599, center 245 264 132 538, center 129 139 139 486,
   center 271 292 146 2064, center 13 14 7 96682, center 27 29 29 8652,
   center 95 102 51 3101, center 68 73 73 1587, center 177 190 95 963,
   center 109 117 117 646, center 259 278 139 1255, center 41 44 22 12180,
   center 55 59 59 2174, center 179 192 96 1687, center 69 74 37 5950,
   center 97 104 52 3146, center 125 134 67 1944, center 153 164 82 1320,
   center 181 194 97 955, center 209 224 112 723, center 237 254 127 566,
   center 265 284 142 1474, center 14 15 15 26983, center 71 76 38 5283,
   center 57 61 61 2213, center 157 168 84 1213, center 100 107 107 766,
   center 243 260 130 1360, center 43 46 23 11929, center 101 108 54 2643,
   center 159 170 85 1145, center 217 232 116 1390, center 29 31 31 6698,
   center 131 140 70 1582, center 102 109 109 1361, center 73 78 39 4283,
   center 161 172 86 1769]

private def chunk41 : List Block :=
  [center 44 47 47 4049, center 103 110 55 2988, center 59 63 63 2296,
   center 133 142 71 1820, center 74 79 79 1477, center 163 174 87 1223,
   center 89 95 95 1029, center 193 206 103 878, center 104 111 111 758,
   center 223 238 119 661, center 119 127 127 582, center 253 270 135 516,
   center 134 143 143 2001, center 15 16 8 74526, center 31 33 33 6713,
   center 109 116 58 2408, center 78 83 83 1233, center 203 216 108 748,
   center 125 133 133 1264, center 47 50 25 9476, center 63 67 67 1693,
   center 205 218 109 1314, center 79 84 42 4638, center 111 118 59 2454,
   center 143 152 76 1518, center 175 186 93 1031, center 207 220 110 746,
   center 239 254 127 564, center 271 288 144 1361, center 16 17 17 21110,
   center 81 86 43 4143, center 65 69 69 1737, center 179 190 95 952,
   center 114 121 121 1430, center 49 52 26 9375, center 115 122 61 2079,
   center 181 192 96 901, center 247 262 131 1094, center 33 35 35 5276,
   center 149 158 79 2085, center 83 88 44 4570, center 50 53 53 3197,
   center 117 124 62 2361, center 67 71 71 1815, center 151 160 80 1439,
   center 84 89 89 1168, center 185 196 98 968, center 101 107 107 815,
   center 219 232 116 695, center 118 125 125 600, center 253 268 134 523,
   center 135 143 143 1894, center 17 18 9 68057, center 53 56 28 9578,
   center 89 94 47 3717, center 125 132 66 1968, center 161 170 85 1217,
   center 197 208 104 827, center 233 246 123 598, center 269 284 142 1319,
   center 18 19 19 16965, center 91 96 48 3336, center 73 77 77 1399,
   center 201 212 106 767]

private def chunk42 : List Block :=
  [center 128 135 135 1152, center 55 58 29 7562, center 129 136 68 1679,
   center 203 214 107 1409, center 37 39 39 5713, center 93 98 49 3697,
   center 56 59 59 2588, center 131 138 69 1912, center 75 79 79 1470,
   center 169 178 89 1166, center 94 99 99 947, center 207 218 109 784,
   center 113 119 119 660, center 245 258 129 564, center 132 139 139 487,
   center 283 298 149 1694, center 19 20 10 55381, center 59 62 31 7838,
   center 99 104 52 3045, center 139 146 73 1613, center 179 188 94 998,
   center 219 230 115 678, center 259 272 136 1342, center 20 21 21 13931,
   center 101 106 53 2744, center 81 85 85 1151, center 223 234 117 1363,
   center 61 64 32 6227, center 143 150 75 1383, center 225 236 118 1161,
   center 41 43 43 4712, center 103 108 54 3052, center 62 65 65 2137,
   center 145 152 76 1580, center 83 87 87 1215, center 187 196 98 964,
   center 104 109 109 783, center 229 240 120 649, center 125 131 131 546,
   center 271 284 142 1740, center 21 22 11 45943, center 65 68 34 6532,
   center 109 114 57 2540, center 153 160 80 1346, center 197 206 103 833,
   center 241 252 126 1441, center 22 23 23 11643, center 111 116 58 2296,
   center 89 93 93 964, center 245 256 128 1141, center 67 70 35 6892,
   center 45 47 47 3953, center 113 118 59 2562, center 68 71 71 1795,
   center 159 166 83 1327, center 91 95 95 1021, center 205 214 107 810,
   center 114 119 119 658, center 251 262 131 545, center 137 143 143 1652,
   center 23 24 12 38726, center 71 74 37 5527, center 119 124 62 2151,
   center 167 174 87 1140]

private def chunk43 : List Block :=
  [center 215 224 112 706, center 263 274 137 1221, center 24 25 25 9876,
   center 121 126 63 1950, center 97 101 101 1566, center 73 76 38 5858,
   center 49 51 51 3364, center 123 128 64 2181, center 74 77 77 1529,
   center 173 180 90 1131, center 99 103 103 870, center 223 232 116 690,
   center 124 129 129 561, center 273 284 142 1607, center 25 26 13 33086,
   center 77 80 40 4737, center 129 134 67 1845, center 181 188 94 978,
   center 233 242 121 1418, center 26 27 27 8482, center 131 136 68 1676,
   center 105 109 109 1346, center 79 82 41 5041, center 53 55 55 2897,
   center 133 138 69 1880, center 80 83 83 1318, center 187 194 97 975,
   center 107 111 111 750, center 241 250 125 595, center 134 139 139 1601,
   center 27 28 14 28593, center 83 86 43 4106, center 139 144 72 1600,
   center 195 202 101 848, center 251 260 130 1230, center 28 29 29 7364,
   center 141 146 73 1456, center 113 117 117 1170, center 85 88 44 4384,
   center 57 59 59 2521, center 143 148 74 1636, center 86 89 89 1148,
   center 201 208 104 849, center 115 119 119 654, center 259 268 134 519,
   center 144 149 149 1395, center 29 30 15 24957, center 89 92 46 3592,
   center 149 154 77 1400, center 209 216 108 1574, center 30 31 31 8314,
   center 91 94 47 3847, center 61 63 63 2214, center 153 158 79 1437,
   center 92 95 95 1008, center 215 222 111 746, center 123 127 127 575,
   center 277 286 143 1438, center 31 32 16 21973, center 95 98 49 3170,
   center 159 164 82 1236, center 223 230 115 1389, center 32 33 33 7346,
   center 97 100 50 3403]

private def chunk44 : List Block :=
  [center 65 67 67 1959, center 163 168 84 1273, center 98 101 101 893,
   center 229 236 118 661, center 131 135 135 1523, center 33 34 17 19494,
   center 101 104 52 2817, center 169 174 87 1099, center 237 244 122 1236,
   center 34 35 35 6538, center 103 106 53 3032, center 69 71 71 1746,
   center 173 178 89 1135, center 104 107 107 796, center 243 250 125 589,
   center 139 143 143 1359, center 35 36 18 17412, center 107 110 55 2520,
   center 179 184 92 984, center 251 258 129 1106, center 36 37 37 5857,
   center 109 112 56 2718, center 73 75 75 1566, center 183 188 94 1018,
   center 110 113 113 714, center 257 264 132 1492, center 37 38 19 19081,
   center 38 39 39 5276, center 115 118 59 2450, center 77 79 79 1413,
   center 193 198 99 918, center 116 119 119 645, center 271 278 139 1347,
   center 39 40 20 17243, center 40 41 41 4778, center 121 124 62 2221,
   center 81 83 83 1281, center 203 208 104 833, center 122 125 125 585,
   center 285 292 146 1222, center 41 42 21 15659, center 42 43 43 4347,
   center 127 130 65 2022, center 85 87 87 1166, center 213 218 109 758,
   center 128 131 131 1405, center 43 44 22 14283, center 44 45 45 3972,
   center 133 136 68 1848, center 89 91 91 1067, center 223 228 114 694,
   center 134 137 137 1286, center 45 46 23 13080, center 46 47 47 3643,
   center 139 142 71 1696, center 93 95 95 979, center 233 238 119 637,
   center 140 143 143 1181, center 47 48 24 12024, center 48 49 49 3354,
   center 145 148 74 1562, center 97 99 99 902, center 243 248 124 1433,
   center 49 50 25 11090]

private def chunk45 : List Block :=
  [center 50 51 51 3098, center 151 154 77 1444, center 101 103 103 834,
   center 253 258 129 1325, center 51 52 26 10261, center 52 53 53 2870,
   center 157 160 80 1338, center 105 107 107 773, center 263 268 134 1229,
   center 53 54 27 9522, center 54 55 55 2666, center 163 166 83 1243,
   center 109 111 111 718, center 273 278 139 1142, center 55 56 28 8860,
   center 56 57 57 2483, center 169 172 86 1159, center 113 115 115 1492,
   center 57 58 29 8264, center 58 59 59 2319, center 175 178 89 1082,
   center 117 119 119 1394, center 59 60 30 7727, center 60 61 61 2170,
   center 181 184 92 1013, center 121 123 123 1305, center 61 62 31 7240,
   center 62 63 63 2035, center 187 190 95 950, center 125 127 127 1225,
   center 63 64 32 6798, center 64 65 65 1912, center 193 196 98 893,
   center 129 131 131 1152, center 65 66 33 6395, center 66 67 67 1800,
   center 199 202 101 1677, center 67 68 34 6027, center 68 69 69 1698,
   center 205 208 104 1582, center 69 70 35 5690, center 70 71 71 1604,
   center 211 214 107 1495, center 71 72 36 5381, center 72 73 73 1518,
   center 217 220 110 1415, center 73 74 37 5096, center 74 75 75 1438,
   center 223 226 113 1341, center 75 76 38 4833, center 76 77 77 1365,
   center 229 232 116 1273, center 77 78 39 4589, center 78 79 79 1297,
   center 235 238 119 1210, center 79 80 40 4364, center 80 81 81 1234,
   center 241 244 122 1151, center 81 82 41 4155, center 82 83 83 2028,
   center 83 84 42 3961, center 84 85 85 1934, center 85 86 43 3780,
   center 86 87 87 1847]

private def chunk46 : List Block :=
  [center 87 88 44 3611, center 88 89 89 1765, center 89 90 45 3453,
   center 90 91 91 1689, center 91 92 46 3305, center 92 93 93 1617,
   center 93 94 47 3167, center 94 95 95 1550, center 95 96 48 3037,
   center 96 97 97 1487, center 97 98 49 4102, center 99 100 50 3940,
   center 101 102 51 3788, center 103 104 52 3645, center 105 106 53 3510,
   center 107 108 54 3382, center 109 110 55 3261, center 111 112 56 3146,
   center 113 114 57 3037, center 115 116 58 2934, center 117 118 59 2836,
   center 119 120 60 2743, center 121 122 61 2654, center 123 124 62 2570,
   center 125 126 63 2489, center 127 128 64 2413, center 129 130 65 2339,
   center 131 132 66 2269, center 133 134 67 2203, center 135 136 68 2139,
   center 137 138 69 2077, center 139 140 70 2019, center 141 142 71 1963,
   center 143 144 72 1909, center 145 146 73 1857, center 147 148 74 1807,
   center 149 150 75 1760, center 151 152 76 1714, center 153 154 77 1670,
   center 155 156 78 1628, center 157 158 79 1587, center 159 160 80 1547,
   center 161 162 81 1510, center 163 164 82 1473, center 165 166 83 1438,
   center 167 168 84 1404, center 169 170 85 1371, center 171 172 86 1340,
   center 173 174 87 1309, center 175 176 88 1280, center 177 178 89 1251,
   center 179 180 90 1224, center 181 182 91 1197, center 183 184 92 1171,
   center 185 186 93 1146, center 187 188 94 1122, center 189 190 95 1099,
   center 191 192 96 1076, center 193 194 97 1054, center 195 196 98 1033,
   center 197 198 99 1012, center 199 200 100 992, center 201 202 101 973,
   center 203 204 102 954]

private def chunk47 : List Block :=
  [center 205 206 103 935, center 207 208 104 917, center 209 210 105 900,
   center 211 212 106 883, center 213 214 107 867, center 215 216 108 851,
   center 217 218 109 835, center 219 220 110 820, center 221 222 111 806,
   center 223 224 112 791, center 225 226 113 777, center 227 228 114 764,
   center 229 230 115 751, center 231 232 116 738, center 233 234 117 725,
   center 235 236 118 713, center 237 238 119 701, center 239 240 120 690,
   center 241 242 121 678, center 243 244 122 667, center 245 246 123 656,
   center 247 248 124 646, center 249 250 125 636, center 251 252 126 626,
   center 253 254 127 616, center 255 256 128 606, center 257 258 129 597,
   center 259 260 130 588, center 261 262 131 579, center 263 264 132 570,
   center 265 266 133 562, center 267 268 134 553, center 269 270 135 545,
   center 271 272 136 537, center 273 274 137 529, center 275 276 138 522,
   center 277 278 139 514, center 279 280 140 507, center 281 282 141 500,
   center 283 284 142 493, center 285 286 143 486, center 287 288 144 479,
   center 289 290 145 473, center 291 292 146 466, center 293 294 147 460,
   center 295 296 148 454, center 297 298 149 448, center 299 300 150 5438]

private def chain48 : List Block := []
private theorem valid48 : Valid denominator scale (endBlock denominator) chain48 :=
  trivial
private theorem weight48 : (chain48.map Block.w).sum = 0 := rfl

private def chain47 : List Block := chunk47 ++ chain48
private theorem valid47 : Valid denominator scale (endBlock denominator) chain47 :=
  valid_append denominator scale (endBlock denominator) chunk47 chain48
    (show Valid denominator scale (endBlock denominator) chunk47 from by decide) valid48
private theorem weight47 : (chain47.map Block.w).sum = 35895 := by
  have h : (chunk47.map Block.w).sum = 35895 := rfl
  rw [chain47, List.map_append, List.sum_append, h, weight48]

private def chain46 : List Block := chunk46 ++ chain47
private theorem valid46 : Valid denominator scale (endBlock denominator) chain46 :=
  valid_append denominator scale (endBlock denominator) chunk46 chain47
    (show Valid denominator scale (center 205 206 103 935) chunk46 from by decide) valid47
private theorem weight46 : (chain46.map Block.w).sum = 167943 := by
  have h : (chunk46.map Block.w).sum = 132048 := rfl
  rw [chain46, List.map_append, List.sum_append, h, weight47]

private def chain45 : List Block := chunk45 ++ chain46
private theorem valid45 : Valid denominator scale (endBlock denominator) chain45 :=
  valid_append denominator scale (endBlock denominator) chunk45 chain46
    (show Valid denominator scale (center 87 88 44 3611) chunk45 from by decide) valid46
private theorem weight45 : (chain45.map Block.w).sum = 351057 := by
  have h : (chunk45.map Block.w).sum = 183114 := rfl
  rw [chain45, List.map_append, List.sum_append, h, weight46]

private def chain44 : List Block := chunk44 ++ chain45
private theorem valid44 : Valid denominator scale (endBlock denominator) chain44 :=
  valid_append denominator scale (endBlock denominator) chunk44 chain45
    (show Valid denominator scale (center 50 51 51 3098) chunk44 from by decide) valid45
private theorem weight44 : (chain44.map Block.w).sum = 591975 := by
  have h : (chunk44.map Block.w).sum = 240918 := rfl
  rw [chain44, List.map_append, List.sum_append, h, weight45]

private def chain43 : List Block := chunk43 ++ chain44
private theorem valid43 : Valid denominator scale (endBlock denominator) chain43 :=
  valid_append denominator scale (endBlock denominator) chunk43 chain44
    (show Valid denominator scale (center 65 67 67 1959) chunk43 from by decide) valid44
private theorem weight43 : (chain43.map Block.w).sum = 842802 := by
  have h : (chunk43.map Block.w).sum = 250827 := rfl
  rw [chain43, List.map_append, List.sum_append, h, weight44]

private def chain42 : List Block := chunk42 ++ chain43
private theorem valid42 : Valid denominator scale (endBlock denominator) chain42 :=
  valid_append denominator scale (endBlock denominator) chunk42 chain43
    (show Valid denominator scale (center 215 224 112 706) chunk42 from by decide) valid43
private theorem weight42 : (chain42.map Block.w).sum = 1135957 := by
  have h : (chunk42.map Block.w).sum = 293155 := rfl
  rw [chain42, List.map_append, List.sum_append, h, weight43]

private def chain41 : List Block := chunk41 ++ chain42
private theorem valid41 : Valid denominator scale (endBlock denominator) chain41 :=
  valid_append denominator scale (endBlock denominator) chunk41 chain42
    (show Valid denominator scale (center 128 135 135 1152) chunk41 from by decide) valid42
private theorem weight41 : (chain41.map Block.w).sum = 1447897 := by
  have h : (chunk41.map Block.w).sum = 311940 := rfl
  rw [chain41, List.map_append, List.sum_append, h, weight42]

private def chain40 : List Block := chunk40 ++ chain41
private theorem valid40 : Valid denominator scale (endBlock denominator) chain40 :=
  valid_append denominator scale (endBlock denominator) chunk40 chain41
    (show Valid denominator scale (center 44 47 47 4049) chunk40 from by decide) valid41
private theorem weight40 : (chain40.map Block.w).sum = 1738023 := by
  have h : (chunk40.map Block.w).sum = 290126 := rfl
  rw [chain40, List.map_append, List.sum_append, h, weight41]

private def chain39 : List Block := chunk39 ++ chain40
private theorem valid39 : Valid denominator scale (endBlock denominator) chain39 :=
  valid_append denominator scale (endBlock denominator) chunk39 chain40
    (show Valid denominator scale (center 86 93 93 1008) chunk39 from by decide) valid40
private theorem weight39 : (chain39.map Block.w).sum = 2082826 := by
  have h : (chunk39.map Block.w).sum = 344803 := rfl
  rw [chain39, List.map_append, List.sum_append, h, weight40]

private def chain38 : List Block := chunk38 ++ chain39
private theorem valid38 : Valid denominator scale (endBlock denominator) chain38 :=
  valid_append denominator scale (endBlock denominator) chunk38 chain39
    (show Valid denominator scale (center 134 147 147 1299) chunk38 from by decide) valid39
private theorem weight38 : (chain38.map Block.w).sum = 2461922 := by
  have h : (chunk38.map Block.w).sum = 379096 := rfl
  rw [chain38, List.map_append, List.sum_append, h, weight39]

private def chain37 : List Block := chunk37 ++ chain38
private theorem valid37 : Valid denominator scale (endBlock denominator) chain37 :=
  valid_append denominator scale (endBlock denominator) chunk37 chain38
    (show Valid denominator scale (center 44 49 49 3759) chunk37 from by decide) valid38
private theorem weight37 : (chain37.map Block.w).sum = 2720331 := by
  have h : (chunk37.map Block.w).sum = 258409 := rfl
  rw [chain37, List.map_append, List.sum_append, h, weight38]

private def chain36 : List Block := chunk36 ++ chain37
private theorem valid36 : Valid denominator scale (endBlock denominator) chain36 :=
  valid_append denominator scale (endBlock denominator) chunk36 chain37
    (show Valid denominator scale (center 55 62 31 6476) chunk36 from by decide) valid37
private theorem weight36 : (chain36.map Block.w).sum = 3185561 := by
  have h : (chunk36.map Block.w).sum = 465230 := rfl
  rw [chain36, List.map_append, List.sum_append, h, weight37]

private def chain35 : List Block := chunk35 ++ chain36
private theorem valid35 : Valid denominator scale (endBlock denominator) chain35 :=
  valid_append denominator scale (endBlock denominator) chunk35 chain36
    (show Valid denominator scale (center 209 240 120 1275) chunk35 from by decide) valid36
private theorem weight35 : (chain35.map Block.w).sum = 3418612 := by
  have h : (chunk35.map Block.w).sum = 233051 := rfl
  rw [chain35, List.map_append, List.sum_append, h, weight36]

private def chain34 : List Block := chunk34 ++ chain35
private theorem valid34 : Valid denominator scale (endBlock denominator) chain34 :=
  valid_append denominator scale (endBlock denominator) chunk34 chain35
    (show Valid denominator scale (center 68 79 79 1341) chunk34 from by decide) valid35
private theorem weight34 : (chain34.map Block.w).sum = 3728885 := by
  have h : (chunk34.map Block.w).sum = 310273 := rfl
  rw [chain34, List.map_append, List.sum_append, h, weight35]

private def chain33 : List Block := chunk33 ++ chain34
private theorem valid33 : Valid denominator scale (endBlock denominator) chain33 :=
  valid_append denominator scale (endBlock denominator) chunk33 chain34
    (show Valid denominator scale (center 95 112 56 2329) chunk33 from by decide) valid34
private theorem weight33 : (chain33.map Block.w).sum = 4383457 := by
  have h : (chunk33.map Block.w).sum = 654572 := rfl
  rw [chain33, List.map_append, List.sum_append, h, weight34]

private def chain32 : List Block := chunk32 ++ chain33
private theorem valid32 : Valid denominator scale (endBlock denominator) chain32 :=
  valid_append denominator scale (endBlock denominator) chunk32 chain33
    (show Valid denominator scale (center 62 75 75 1392) chunk32 from by decide) valid33
private theorem weight32 : (chain32.map Block.w).sum = 4634493 := by
  have h : (chunk32.map Block.w).sum = 251036 := rfl
  rw [chain32, List.map_append, List.sum_append, h, weight33]

private def chain31 : List Block := chunk31 ++ chain32
private theorem valid31 : Valid denominator scale (endBlock denominator) chain31 :=
  valid_append denominator scale (endBlock denominator) chunk31 chain32
    (show Valid denominator scale (center 137 168 84 1155) chunk31 from by decide) valid32
private theorem weight31 : (chain31.map Block.w).sum = 5067744 := by
  have h : (chunk31.map Block.w).sum = 433251 := rfl
  rw [chain31, List.map_append, List.sum_append, h, weight32]

private def chain30 : List Block := chunk30 ++ chain31
private theorem valid30 : Valid denominator scale (endBlock denominator) chain30 :=
  valid_append denominator scale (endBlock denominator) chunk30 chain31
    (show Valid denominator scale (center 179 224 112 697) chunk30 from by decide) valid31
private theorem weight30 : (chain30.map Block.w).sum = 5276903 := by
  have h : (chunk30.map Block.w).sum = 209159 := rfl
  rw [chain30, List.map_append, List.sum_append, h, weight31]

private def chain29 : List Block := chunk29 ++ chain30
private theorem valid29 : Valid denominator scale (endBlock denominator) chain29 :=
  valid_append denominator scale (endBlock denominator) chunk29 chain30
    (show Valid denominator scale (center 161 204 102 783) chunk29 from by decide) valid30
private theorem weight29 : (chain29.map Block.w).sum = 5586604 := by
  have h : (chunk29.map Block.w).sum = 309701 := rfl
  rw [chain29, List.map_append, List.sum_append, h, weight30]

private def chain28 : List Block := chunk28 ++ chain29
private theorem valid28 : Valid denominator scale (endBlock denominator) chain28 :=
  valid_append denominator scale (endBlock denominator) chunk28 chain29
    (show Valid denominator scale (center 59 76 38 5486) chunk28 from by decide) valid29
private theorem weight28 : (chain28.map Block.w).sum = 6666845 := by
  have h : (chunk28.map Block.w).sum = 1080241 := rfl
  rw [chain28, List.map_append, List.sum_append, h, weight29]

private def chain27 : List Block := chunk27 ++ chain28
private theorem valid27 : Valid denominator scale (endBlock denominator) chain27 :=
  valid_append denominator scale (endBlock denominator) chunk27 chain28
    (show Valid denominator scale (center 73 98 49 3523) chunk27 from by decide) valid28
private theorem weight27 : (chain27.map Block.w).sum = 6876835 := by
  have h : (chunk27.map Block.w).sum = 209990 := rfl
  rw [chain27, List.map_append, List.sum_append, h, weight28]

private def chain26 : List Block := chunk26 ++ chain27
private theorem valid26 : Valid denominator scale (endBlock denominator) chain26 :=
  valid_append denominator scale (endBlock denominator) chunk26 chain27
    (show Valid denominator scale (center 58 79 79 1158) chunk26 from by decide) valid27
private theorem weight26 : (chain26.map Block.w).sum = 7158777 := by
  have h : (chunk26.map Block.w).sum = 281942 := rfl
  rw [chain26, List.map_append, List.sum_append, h, weight27]

private def chain25 : List Block := chunk25 ++ chain26
private theorem valid25 : Valid denominator scale (endBlock denominator) chain25 :=
  valid_append denominator scale (endBlock denominator) chunk25 chain26
    (show Valid denominator scale (center 57 79 79 1289) chunk25 from by decide) valid26
private theorem weight25 : (chain25.map Block.w).sum = 7460417 := by
  have h : (chunk25.map Block.w).sum = 301640 := rfl
  rw [chain25, List.map_append, List.sum_append, h, weight26]

private def chain24 : List Block := chunk24 ++ chain25
private theorem valid24 : Valid denominator scale (endBlock denominator) chain24 :=
  valid_append denominator scale (endBlock denominator) chunk24 chain25
    (show Valid denominator scale (center 109 154 77 1319) chunk24 from by decide) valid25
private theorem weight24 : (chain24.map Block.w).sum = 7796900 := by
  have h : (chunk24.map Block.w).sum = 336483 := rfl
  rw [chain24, List.map_append, List.sum_append, h, weight25]

private def chain23 : List Block := chunk23 ++ chain24
private theorem valid23 : Valid denominator scale (endBlock denominator) chain23 :=
  valid_append denominator scale (endBlock denominator) chunk23 chain24
    (show Valid denominator scale (center 43 62 31 6893) chunk23 from by decide) valid24
private theorem weight23 : (chain23.map Block.w).sum = 8077234 := by
  have h : (chunk23.map Block.w).sum = 280334 := rfl
  rw [chain23, List.map_append, List.sum_append, h, weight24]

private def chain22 : List Block := chunk22 ++ chain23
private theorem valid22 : Valid denominator scale (endBlock denominator) chain22 :=
  valid_append denominator scale (endBlock denominator) chunk22 chain23
    (show Valid denominator scale (center 49 72 36 5571) chunk22 from by decide) valid23
private theorem weight22 : (chain22.map Block.w).sum = 8647467 := by
  have h : (chunk22.map Block.w).sum = 570233 := rfl
  rw [chain22, List.map_append, List.sum_append, h, weight23]

private def chain21 : List Block := chunk21 ++ chain22
private theorem valid21 : Valid denominator scale (endBlock denominator) chain21 :=
  valid_append denominator scale (endBlock denominator) chunk21 chain22
    (show Valid denominator scale (center 95 144 72 1349) chunk21 from by decide) valid22
private theorem weight21 : (chain21.map Block.w).sum = 8907159 := by
  have h : (chunk21.map Block.w).sum = 259692 := rfl
  rw [chain21, List.map_append, List.sum_append, h, weight22]

private def chain20 : List Block := chunk20 ++ chain21
private theorem valid20 : Valid denominator scale (endBlock denominator) chain20 :=
  valid_append denominator scale (endBlock denominator) chunk20 chain21
    (show Valid denominator scale (center 163 252 126 1379) chunk20 from by decide) valid21
private theorem weight20 : (chain20.map Block.w).sum = 9203222 := by
  have h : (chunk20.map Block.w).sum = 296063 := rfl
  rw [chain20, List.map_append, List.sum_append, h, weight21]

private def chain19 : List Block := chunk19 ++ chain20
private theorem valid19 : Valid denominator scale (endBlock denominator) chain19 :=
  valid_append denominator scale (endBlock denominator) chunk19 chain20
    (show Valid denominator scale (center 31 49 49 2898) chunk19 from by decide) valid20
private theorem weight19 : (chain19.map Block.w).sum = 9593882 := by
  have h : (chunk19.map Block.w).sum = 390660 := rfl
  rw [chain19, List.map_append, List.sum_append, h, weight20]

private def chain18 : List Block := chunk18 ++ chain19
private theorem valid18 : Valid denominator scale (endBlock denominator) chain18 :=
  valid_append denominator scale (endBlock denominator) chunk18 chain19
    (show Valid denominator scale (center 53 86 43 3258) chunk18 from by decide) valid19
private theorem weight18 : (chain18.map Block.w).sum = 9984116 := by
  have h : (chunk18.map Block.w).sum = 390234 := rfl
  rw [chain18, List.map_append, List.sum_append, h, weight19]

private def chain17 : List Block := chunk17 ++ chain18
private theorem valid17 : Valid denominator scale (endBlock denominator) chain17 :=
  valid_append denominator scale (endBlock denominator) chunk17 chain18
    (show Valid denominator scale (center 109 182 91 909) chunk17 from by decide) valid18
private theorem weight17 : (chain17.map Block.w).sum = 10313065 := by
  have h : (chunk17.map Block.w).sum = 328949 := rfl
  rw [chain17, List.map_append, List.sum_append, h, weight18]

private def chain16 : List Block := chunk16 ++ chain17
private theorem valid16 : Valid denominator scale (endBlock denominator) chain16 :=
  valid_append denominator scale (endBlock denominator) chunk16 chain17
    (show Valid denominator scale (center 7 12 6 108527) chunk16 from by decide) valid17
private theorem weight16 : (chain16.map Block.w).sum = 13363842 := by
  have h : (chunk16.map Block.w).sum = 3050777 := rfl
  rw [chain16, List.map_append, List.sum_append, h, weight17]

private def chain15 : List Block := chunk15 ++ chain16
private theorem valid15 : Valid denominator scale (endBlock denominator) chain15 :=
  valid_append denominator scale (endBlock denominator) chunk15 chain16
    (show Valid denominator scale (center 38 77 77 1177) chunk15 from by decide) valid16
private theorem weight15 : (chain15.map Block.w).sum = 13515618 := by
  have h : (chunk15.map Block.w).sum = 151776 := rfl
  rw [chain15, List.map_append, List.sum_append, h, weight16]

private def chain14 : List Block := chunk14 ++ chain15
private theorem valid14 : Valid denominator scale (endBlock denominator) chain14 :=
  valid_append denominator scale (endBlock denominator) chunk14 chain15
    (show Valid denominator scale (center 57 118 59 1625) chunk14 from by decide) valid15
private theorem weight14 : (chain14.map Block.w).sum = 13729456 := by
  have h : (chunk14.map Block.w).sum = 213838 := rfl
  rw [chain14, List.map_append, List.sum_append, h, weight15]

private def chain13 : List Block := chunk13 ++ chain14
private theorem valid13 : Valid denominator scale (endBlock denominator) chain13 :=
  valid_append denominator scale (endBlock denominator) chunk13 chain14
    (show Valid denominator scale (center 31 66 33 5113) chunk13 from by decide) valid14
private theorem weight13 : (chain13.map Block.w).sum = 13954777 := by
  have h : (chunk13.map Block.w).sum = 225321 := rfl
  rw [chain13, List.map_append, List.sum_append, h, weight14]

private def chain12 : List Block := chunk12 ++ chain13
private theorem valid12 : Valid denominator scale (endBlock denominator) chain12 :=
  valid_append denominator scale (endBlock denominator) chunk12 chain13
    (show Valid denominator scale (center 26 57 57 1754) chunk12 from by decide) valid13
private theorem weight12 : (chain12.map Block.w).sum = 14217418 := by
  have h : (chunk12.map Block.w).sum = 262641 := rfl
  rw [chain12, List.map_append, List.sum_append, h, weight13]

private def chain11 : List Block := chunk11 ++ chain12
private theorem valid11 : Valid denominator scale (endBlock denominator) chain11 :=
  valid_append denominator scale (endBlock denominator) chunk11 chain12
    (show Valid denominator scale (center 67 152 76 1039) chunk11 from by decide) valid12
private theorem weight11 : (chain11.map Block.w).sum = 14528879 := by
  have h : (chunk11.map Block.w).sum = 311461 := rfl
  rw [chain11, List.map_append, List.sum_append, h, weight12]

private def chain10 : List Block := chunk10 ++ chain11
private theorem valid10 : Valid denominator scale (endBlock denominator) chain10 :=
  valid_append denominator scale (endBlock denominator) chunk10 chain11
    (show Valid denominator scale (center 52 123 123 1322) chunk10 from by decide) valid11
private theorem weight10 : (chain10.map Block.w).sum = 14811727 := by
  have h : (chunk10.map Block.w).sum = 282848 := rfl
  rw [chain10, List.map_append, List.sum_append, h, weight11]

private def chain9 : List Block := chunk9 ++ chain10
private theorem valid9 : Valid denominator scale (endBlock denominator) chain9 :=
  valid_append denominator scale (endBlock denominator) chunk9 chain10
    (show Valid denominator scale (center 13 32 16 15194) chunk9 from by decide) valid10
private theorem weight9 : (chain9.map Block.w).sum = 15127391 := by
  have h : (chunk9.map Block.w).sum = 315664 := rfl
  rw [chain9, List.map_append, List.sum_append, h, weight10]

private def chain8 : List Block := chunk8 ++ chain9
private theorem valid8 : Valid denominator scale (endBlock denominator) chain8 :=
  valid_append denominator scale (endBlock denominator) chunk8 chain9
    (show Valid denominator scale (center 59 152 76 1019) chunk8 from by decide) valid9
private theorem weight8 : (chain8.map Block.w).sum = 15481744 := by
  have h : (chunk8.map Block.w).sum = 354353 := rfl
  rw [chain8, List.map_append, List.sum_append, h, weight9]

private def chain7 : List Block := chunk7 ++ chain8
private theorem valid7 : Valid denominator scale (endBlock denominator) chain7 :=
  valid_append denominator scale (endBlock denominator) chunk7 chain8
    (show Valid denominator scale (center 81 220 110 1206) chunk7 from by decide) valid8
private theorem weight7 : (chain7.map Block.w).sum = 15769223 := by
  have h : (chunk7.map Block.w).sum = 287479 := rfl
  rw [chain7, List.map_append, List.sum_append, h, weight8]

private def chain6 : List Block := chunk6 ++ chain7
private theorem valid6 : Valid denominator scale (endBlock denominator) chain6 :=
  valid_append denominator scale (endBlock denominator) chunk6 chain7
    (show Valid denominator scale (center 7 20 10 36051) chunk6 from by decide) valid7
private theorem weight6 : (chain6.map Block.w).sum = 16211389 := by
  have h : (chunk6.map Block.w).sum = 442166 := rfl
  rw [chain6, List.map_append, List.sum_append, h, weight7]

private def chain5 : List Block := chunk5 ++ chain6
private theorem valid5 : Valid denominator scale (endBlock denominator) chain5 :=
  valid_append denominator scale (endBlock denominator) chunk5 chain6
    (show Valid denominator scale (center 29 89 89 1417) chunk5 from by decide) valid6
private theorem weight5 : (chain5.map Block.w).sum = 16472070 := by
  have h : (chunk5.map Block.w).sum = 260681 := rfl
  rw [chain5, List.map_append, List.sum_append, h, weight6]

private def chain4 : List Block := chunk4 ++ chain5
private theorem valid4 : Valid denominator scale (endBlock denominator) chain4 :=
  valid_append denominator scale (endBlock denominator) chunk4 chain5
    (show Valid denominator scale (center 67 218 109 1351) chunk4 from by decide) valid5
private theorem weight4 : (chain4.map Block.w).sum = 16807656 := by
  have h : (chunk4.map Block.w).sum = 335586 := rfl
  rw [chain4, List.map_append, List.sum_append, h, weight5]

private def chain3 : List Block := chunk3 ++ chain4
private theorem valid3 : Valid denominator scale (endBlock denominator) chain3 :=
  valid_append denominator scale (endBlock denominator) chunk3 chain4
    (show Valid denominator scale (center 69 242 121 583) chunk3 from by decide) valid4
private theorem weight3 : (chain3.map Block.w).sum = 17545962 := by
  have h : (chunk3.map Block.w).sum = 738306 := rfl
  rw [chain3, List.map_append, List.sum_append, h, weight4]

private def chain2 : List Block := chunk2 ++ chain3
private theorem valid2 : Valid denominator scale (endBlock denominator) chain2 :=
  valid_append denominator scale (endBlock denominator) chunk2 chain3
    (show Valid denominator scale (center 25 102 51 1867) chunk2 from by decide) valid3
private theorem weight2 : (chain2.map Block.w).sum = 17753931 := by
  have h : (chunk2.map Block.w).sum = 207969 := rfl
  rw [chain2, List.map_append, List.sum_append, h, weight3]

private def chain1 : List Block := chunk1 ++ chain2
private theorem valid1 : Valid denominator scale (endBlock denominator) chain1 :=
  valid_append denominator scale (endBlock denominator) chunk1 chain2
    (show Valid denominator scale (center 29 128 64 1073) chunk1 from by decide) valid2
private theorem weight1 : (chain1.map Block.w).sum = 18099266 := by
  have h : (chunk1.map Block.w).sum = 345335 := rfl
  rw [chain1, List.map_append, List.sum_append, h, weight2]

private def chain0 : List Block := chunk0 ++ chain1
private theorem valid0 : Valid denominator scale (endBlock denominator) chain0 :=
  valid_append denominator scale (endBlock denominator) chunk0 chain1
    (show Valid denominator scale (center 35 176 88 560) chunk0 from by decide) valid1
private theorem weight0 : (chain0.map Block.w).sum = 20194892 := by
  have h : (chunk0.map Block.w).sum = 2095626 := rfl
  rw [chain0, List.map_append, List.sum_append, h, weight1]

end MO290565

open MO290565 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290565.main) := by
  apply refute_of_certificate (m := denominator) (b := scale) (by decide) (by decide) chain0 valid0
  rw [weight0]
  decide
