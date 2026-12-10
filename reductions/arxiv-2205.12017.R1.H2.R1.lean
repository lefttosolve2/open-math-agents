import OMAReductions.R_arxiv_2205_12017_R1

-- Reduction arxiv-2205.12017.R1.H2.R1 of step arxiv-2205.12017.R1.H2
-- Credit: @Carson1903

/-!
Discharges the 4-element and 5-element cases of `arxiv-2205.12017.R1.H2` unconditionally for
every additive commutative group `G` and splits the remaining four cardinalities (`6`, `7`, `8`,
`9`) into individual hypotheses `H1` through `H4`.

Proof summary:
* `|A| = 4`: if some 3-element subset sums to `0`, place the remaining element in the second
  position with two non-opposite neighbours; otherwise avoid adjacent opposite pairs by a 4-point
  path lemma.
* `|A| = 5`: classify by the number of opposite pairs `{x, -x}` in `A` (`2`, `1`, or `0`).
  - Two opposite pairs `{a, b}`, `{c, d}` force the total sum to equal the fifth element `e`; one
    of `[a, c, e, d, b]` or `[a, d, e, c, b]` avoids all proper zero subsums.
  - One opposite pair `{a, b}` splits on whether the total sum lies in `{a, b}`, equals `0`, or
    lies outside `{0, a, b}`.
  - Zero opposite pairs reduce directly to the same 4-point path lemma avoiding the total sum.
-/

namespace OMA.R_arxiv_2205_12017_R1_H2_R1

open OMA.S_arxiv_2205_12017

private lemma eq_zero_of_add_eq_self {G : Type} [AddCommGroup G] {x y : G}
    (h : x = x + y) : y = 0 := by
  apply add_left_cancel (a := x)
  rw [add_zero]
  exact h.symm

private lemma ne_of_add_eq {G : Type} [AddCommGroup G] {x y z t : G}
    (hxy : x + y = t) (hyz : y ≠ z) : x + z ≠ t := fun h =>
  hyz (add_left_cancel (hxy.trans h.symm))

private lemma ne_of_add_eq' {G : Type} [AddCommGroup G] {x y z t : G}
    (hxy : x + y = t) (hxz : x ≠ z) : z + y ≠ t := fun h =>
  hxz (add_right_cancel (hxy.trans h.symm))

/-- Any 4 distinct elements in an additive commutative group can be ordered as `(q₀, q₁, q₂, q₃)`
so that none of the three adjacent sums equals a given `t`. -/
private lemma four_path_avoid {G : Type} [AddCommGroup G] [DecidableEq G]
    (t a b c d : G)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ q₀ q₁ q₂ q₃ : G,
      ({q₀, q₁, q₂, q₃} : Finset G) = {a, b, c, d} ∧
      q₀ ≠ q₁ ∧ q₀ ≠ q₂ ∧ q₀ ≠ q₃ ∧ q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₂ ≠ q₃ ∧
      q₀ + q₁ ≠ t ∧ q₁ + q₂ ≠ t ∧ q₂ + q₃ ≠ t := by
  by_cases h1 : a + b = t
  · refine ⟨a, c, b, d, ?_, hac, hab, had, hbc.symm, hcd, hbd,
      ne_of_add_eq h1 hbc, ?_, ?_⟩
    · ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    · exact ne_of_add_eq' h1 hac
    · rw [add_comm]; exact ne_of_add_eq' h1 had
  · by_cases h2 : b + c = t
    · refine ⟨b, a, c, d, ?_, hab.symm, hbc, hbd, hac, had, hcd,
        by rwa [add_comm], ne_of_add_eq' h2 hab.symm, ?_⟩
      · ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
      · rw [add_comm]; exact ne_of_add_eq' h2 hbd
    · by_cases h3 : c + d = t
      · refine ⟨c, a, d, b, ?_, hac.symm, hcd, hbc.symm, had, hab, hbd.symm,
          ne_of_add_eq h3 had.symm, ne_of_add_eq' h3 hac.symm, ?_⟩
        · ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
        · rw [add_comm]; exact ne_of_add_eq' h3 hbc.symm
      · exact ⟨a, b, c, d, rfl, hab, hac, had, hbc, hbd, hcd, h1, h2, h3⟩

private lemma four_list {G : Type} [AddCommGroup G] (a b c d : G)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : a + b ≠ 0) (hbc : b + c ≠ 0) (hcd : c + d ≠ 0)
    (habc : a + b + c ≠ 0) (hbcd : b + c + d ≠ 0) :
    ∀ i j : ℕ, i < j → j ≤ [a, b, c, d].length →
      ([a, b, c, d].take i).sum = ([a, b, c, d].take j).sum →
      i = 0 ∧ j = [a, b, c, d].length := by
  intro i j hij hj hs
  simp only [List.length_cons, List.length_nil] at hj ⊢
  interval_cases j <;> interval_cases i <;> simp at hs ⊢
  · exact ha hs.symm
  · exact hab hs.symm
  · exact hb hs
  · exact habc (by simpa [add_assoc] using hs.symm)
  · exact hbc hs
  · exact hc hs
  · exact hbcd (by simpa [add_assoc] using hs)
  · exact hcd (by simpa [add_assoc] using hs)
  · exact hd hs

private lemma four_seq {G : Type} [AddCommGroup G] [DecidableEq G] (A : Finset G)
    (a b c d : G) (hA : A = {a, b, c, d})
    (hab' : a ≠ b) (hac' : a ≠ c) (had' : a ≠ d) (hbc' : b ≠ c) (hbd' : b ≠ d) (hcd' : c ≠ d)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : a + b ≠ 0) (hbc : b + c ≠ 0) (hcd : c + d ≠ 0)
    (habc : a + b + c ≠ 0) (hbcd : b + c + d ≠ 0) :
    Sequenceable A := by
  refine ⟨[a, b, c, d], ?_, ?_, four_list a b c d ha hb hc hd hab hbc hcd habc hbcd⟩
  · simp [hab', hac', had', hbc', hbd', hcd']
  · rw [hA]; ext x; simp

private lemma four_of_sum_three_zero {G : Type} [AddCommGroup G] [DecidableEq G] (A : Finset G)
    (x y z w : G) (hA : A = {x, y, z, w})
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (hsum : x + y + z = 0) : Sequenceable A := by
  have hyz0 : y + z ≠ 0 := fun h => hx (by rw [add_assoc, h, add_zero] at hsum; exact hsum)
  have hzx0 : z + x ≠ 0 := fun h => hy (by
    have h' : z + x + y = 0 := by rw [← hsum]; abel
    rw [h, zero_add] at h'; exact h')
  by_cases hwx : w + x = 0
  · have hwy : w + y ≠ 0 := ne_of_add_eq hwx hxy
    have hwz : w + z ≠ 0 := ne_of_add_eq hwx hxz
    refine four_seq A y w z x ?_
      hyw hyz hxy.symm hzw.symm hxw.symm hxz.symm hy hw hz hx
      (by rw [add_comm]; exact hwy) hwz hzx0 ?_ ?_
    · rw [hA]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    · intro h
      have : w = x := by
        have h1 : y + w + z = (x + y + z) + w - x := by abel
        rw [h, hsum, zero_add] at h1
        exact sub_eq_zero.mp h1.symm
      exact hxw this.symm
    · intro h
      have : w = y := by
        have h1 : w + z + x = (x + y + z) + w - y := by abel
        rw [h, hsum, zero_add] at h1
        exact sub_eq_zero.mp h1.symm
      exact hyw this.symm
  · by_cases hwy : w + y = 0
    · have hwz : w + z ≠ 0 := ne_of_add_eq hwy hyz
      refine four_seq A x w z y ?_
        hxw hxz hxy hzw.symm hyw.symm hyz.symm hx hw hz hy
        (by rw [add_comm]; exact hwx) hwz (by rw [add_comm]; exact hyz0) ?_ ?_
      · rw [hA]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
      · intro h
        have : w = y := by
          have h1 : x + w + z = (x + y + z) + w - y := by abel
          rw [h, hsum, zero_add] at h1
          exact sub_eq_zero.mp h1.symm
        exact hyw this.symm
      · intro h
        have : w = x := by
          have h1 : w + z + y = (x + y + z) + w - x := by abel
          rw [h, hsum, zero_add] at h1
          exact sub_eq_zero.mp h1.symm
        exact hxw this.symm
    · refine four_seq A x w y z ?_
        hxw hxy hxz hyw.symm hzw.symm hyz hx hw hy hz
        (by rw [add_comm]; exact hwx) hwy hyz0 ?_ ?_
      · rw [hA]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
      · intro h
        have : w = z := by
          have h1 : x + w + y = (x + y + z) + w - z := by abel
          rw [h, hsum, zero_add] at h1
          exact sub_eq_zero.mp h1.symm
        exact hzw this.symm
      · intro h
        have : w = x := by
          have h1 : w + y + z = (x + y + z) + w - x := by abel
          rw [h, hsum, zero_add] at h1
          exact sub_eq_zero.mp h1.symm
        exact hxw this.symm

private lemma card_four {G : Type} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (h0 : (0 : G) ∉ A) (hcard : A.card = 4) : Sequenceable A := by
  obtain ⟨a, s, has, rfl, hcard3⟩ := Finset.card_eq_succ.mp hcard
  obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_three.mp hcard3
  have hab : a ≠ b := fun h => has (by simp [h])
  have hac : a ≠ c := fun h => has (by simp [h])
  have had : a ≠ d := fun h => has (by simp [h])
  have ha0 : a ≠ 0 := fun h => h0 (by simp [h])
  have hb0 : b ≠ 0 := fun h => h0 (by simp [h])
  have hc0 : c ≠ 0 := fun h => h0 (by simp [h])
  have hd0 : d ≠ 0 := fun h => h0 (by simp [h])
  by_cases h1 : a + b + c = 0
  · exact four_of_sum_three_zero {a, b, c, d} a b c d rfl hab hac had hbc hbd hcd ha0 hb0 hc0 hd0 h1
  · by_cases h2 : a + b + d = 0
    · refine four_of_sum_three_zero {a, b, c, d} a b d c ?_
        hab had hac hbd hbc hcd.symm ha0 hb0 hd0 hc0 h2
      ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    · by_cases h3 : a + c + d = 0
      · refine four_of_sum_three_zero {a, b, c, d} a c d b ?_
          hac had hab hcd hbc.symm hbd.symm ha0 hc0 hd0 hb0 h3
        ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
      · by_cases h4 : b + c + d = 0
        · refine four_of_sum_three_zero {a, b, c, d} b c d a ?_
            hbc hbd hab.symm hcd hac.symm had.symm hb0 hc0 hd0 ha0 h4
          ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
        · obtain ⟨q₀, q₁, q₂, q₃, hqset, h01, h02, h03, h12, h13, h23, hs01, hs12, hs23⟩ :=
            four_path_avoid 0 a b c d hab hac had hbc hbd hcd
          have hmem : ∀ t, t ∈ ({q₀, q₁, q₂, q₃} : Finset G) → t ∈ ({a, b, c, d} : Finset G) := by
            intro t ht; rw [← hqset]; exact ht
          have hq0 : q₀ ≠ 0 := fun h => h0 (h ▸ hmem q₀ (by simp))
          have hq1 : q₁ ≠ 0 := fun h => h0 (h ▸ hmem q₁ (by simp))
          have hq2 : q₂ ≠ 0 := fun h => h0 (h ▸ hmem q₂ (by simp))
          have hq3 : q₃ ≠ 0 := fun h => h0 (h ▸ hmem q₃ (by simp))
          have hS : q₀ + q₁ + q₂ + q₃ = a + b + c + d := by
            have hsum1 : ({q₀, q₁, q₂, q₃} : Finset G).sum id = q₀ + q₁ + q₂ + q₃ := by
              simp [Finset.sum_insert, h01, h02, h03, h12, h13, h23]; abel
            have hsum2 : ({a, b, c, d} : Finset G).sum id = a + b + c + d := by
              simp [Finset.sum_insert, hab, hac, had, hbc, hbd, hcd]; abel
            rw [← hsum1, hqset, hsum2]
          have hno3 : ∀ u : G, u ∈ ({a, b, c, d} : Finset G) → a + b + c + d - u ≠ 0 := by
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with hu | hu | hu | hu
            · intro h; rw [hu] at h; apply h4; have : b + c + d = a + b + c + d - a := by abel
              rw [this, h]
            · intro h; rw [hu] at h; apply h3; have : a + c + d = a + b + c + d - b := by abel
              rw [this, h]
            · intro h; rw [hu] at h; apply h2; have : a + b + d = a + b + c + d - c := by abel
              rw [this, h]
            · intro h; rw [hu] at h; apply h1; have : a + b + c = a + b + c + d - d := by abel
              rw [this, h]
          refine four_seq {a, b, c, d} q₀ q₁ q₂ q₃ hqset.symm
            h01 h02 h03 h12 h13 h23 hq0 hq1 hq2 hq3 hs01 hs12 hs23 ?_ ?_
          · have hq3m : q₃ ∈ ({a, b, c, d} : Finset G) := by rw [← hqset]; simp
            have := hno3 q₃ hq3m
            intro h; apply this; rw [← hS]; have : q₀ + q₁ + q₂ + q₃ - q₃ = q₀ + q₁ + q₂ := by abel
            rw [this, h]
          · have hq0m : q₀ ∈ ({a, b, c, d} : Finset G) := by rw [← hqset]; simp
            have := hno3 q₀ hq0m
            intro h; apply this; rw [← hS]; have : q₀ + q₁ + q₂ + q₃ - q₀ = q₁ + q₂ + q₃ := by abel
            rw [this, h]

private lemma five_list {G : Type} [AddCommGroup G] (a b c d e : G)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hab : a + b ≠ 0) (hbc : b + c ≠ 0) (hcd : c + d ≠ 0) (hde : d + e ≠ 0)
    (habc : a + b + c ≠ 0) (hbcd : b + c + d ≠ 0) (hcde : c + d + e ≠ 0)
    (habcd : a + b + c + d ≠ 0) (hbcde : b + c + d + e ≠ 0) :
    ∀ i j : ℕ, i < j → j ≤ [a, b, c, d, e].length →
      ([a, b, c, d, e].take i).sum = ([a, b, c, d, e].take j).sum →
      i = 0 ∧ j = [a, b, c, d, e].length := by
  intro i j hij hj hs
  simp only [List.length_cons, List.length_nil] at hj ⊢
  interval_cases j <;> interval_cases i <;> simp at hs ⊢
  · exact ha hs.symm
  · exact hab hs.symm
  · exact hb hs
  · exact habc (by simpa [add_assoc] using hs.symm)
  · exact hbc hs
  · exact hc hs
  · exact habcd (by simpa [add_assoc] using hs.symm)
  · exact hbcd (by simpa [add_assoc] using hs)
  · exact hcd (by simpa [add_assoc] using hs)
  · exact hd hs
  · exact hbcde (by simpa [add_assoc] using hs)
  · exact hcde (by simpa [add_assoc] using hs)
  · exact hde (by simpa [add_assoc] using hs)
  · exact he hs

/-- Five-element sequencing criterion expressed via total sum `S = a + b + c + d + e`:
avoiding `0` on the four path edges, avoiding `S` on the two end edges and the closing edge,
and ensuring neither endpoint equals `S`. -/
private lemma five_seq_via_sum {G : Type} [AddCommGroup G] [DecidableEq G] (A : Finset G)
    (a b c d e S : G) (hA : A = {a, b, c, d, e}) (hS : a + b + c + d + e = S)
    (hab' : a ≠ b) (hac' : a ≠ c) (had' : a ≠ d) (hae' : a ≠ e)
    (hbc' : b ≠ c) (hbd' : b ≠ d) (hbe' : b ≠ e)
    (hcd' : c ≠ d) (hce' : c ≠ e) (hde' : d ≠ e)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (haS : a ≠ S) (heS : e ≠ S)
    (hab0 : a + b ≠ 0) (hbc0 : b + c ≠ 0) (hcd0 : c + d ≠ 0) (hde0 : d + e ≠ 0)
    (habS : a + b ≠ S) (hdeS : d + e ≠ S) (haeS : a + e ≠ S) :
    Sequenceable A := by
  have habc : a + b + c ≠ 0 := fun h => hdeS (by
    rw [← hS]; have : a + b + c + d + e = (a + b + c) + (d + e) := by abel
    rw [this, h, zero_add])
  have hbcd : b + c + d ≠ 0 := fun h => haeS (by
    rw [← hS]; have : a + b + c + d + e = (b + c + d) + (a + e) := by abel
    rw [this, h, zero_add])
  have hcde : c + d + e ≠ 0 := fun h => habS (by
    rw [← hS]; have : a + b + c + d + e = (c + d + e) + (a + b) := by abel
    rw [this, h, zero_add])
  have habcd : a + b + c + d ≠ 0 := fun h => heS (by
    rw [← hS, h, zero_add])
  have hbcde : b + c + d + e ≠ 0 := fun h => haS (by
    rw [← hS]; have : a + b + c + d + e = (b + c + d + e) + a := by abel
    rw [this, h, zero_add])
  refine ⟨[a, b, c, d, e], ?_, ?_,
    five_list a b c d e ha hb hc hd he hab0 hbc0 hcd0 hde0 habc hbcd hcde habcd hbcde⟩
  · simp [hab', hac', had', hae', hbc', hbd', hbe', hcd', hce', hde']
  · rw [hA]; ext x; simp

/-- Case of 5 elements with two opposite pairs `a + b = 0` and `c + d = 0`. -/
private lemma five_two_pairs {G : Type} [AddCommGroup G] [DecidableEq G] (A : Finset G)
    (a b c d e : G) (hA : A = {a, b, c, d, e})
    (hab' : a ≠ b) (hac' : a ≠ c) (had' : a ≠ d) (hae' : a ≠ e)
    (hbc' : b ≠ c) (hbd' : b ≠ d) (hbe' : b ≠ e)
    (hcd' : c ≠ d) (hce' : c ≠ e) (hde' : d ≠ e)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hab : a + b = 0) (hcd : c + d = 0) : Sequenceable A := by
  have hS : a + c + e + d + b = e := by
    have : a + c + e + d + b = (a + b) + (c + d) + e := by abel
    rw [this, hab, hcd, zero_add, zero_add]
  have hS' : a + d + e + c + b = e := by
    have : a + d + e + c + b = (a + b) + (c + d) + e := by abel
    rw [this, hab, hcd, zero_add, zero_add]
  have hac0 : a + c ≠ 0 := ne_of_add_eq hab hbc'
  have had0 : a + d ≠ 0 := ne_of_add_eq hab hbd'
  have hce0 : c + e ≠ 0 := ne_of_add_eq hcd hde'
  have hde0 : d + e ≠ 0 := by rw [add_comm]; exact ne_of_add_eq' hcd hce'
  have hed0 : e + d ≠ 0 := by rw [add_comm]; exact hde0
  have hec0 : e + c ≠ 0 := by rw [add_comm]; exact hce0
  have hdb0 : d + b ≠ 0 := ne_of_add_eq' hab had'
  have hcb0 : c + b ≠ 0 := ne_of_add_eq' hab hac'
  have habE : a + b ≠ e := by rw [hab]; exact he.symm
  have hA1 : A = {a, d, e, c, b} := by
    rw [hA]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
  have hA2 : A = {a, c, e, d, b} := by
    rw [hA]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
  by_cases h1 : a + c = e
  · exact five_seq_via_sum A a d e c b e hA1 hS'
      had' hae' hac' hab' hde' hcd'.symm hbd'.symm hce'.symm hbe'.symm hbc'.symm
      ha hd he hc hb hae' hbe' had0 hde0 hec0 hcb0
      (ne_of_add_eq h1 hcd') (by rw [add_comm]; exact ne_of_add_eq' h1 hab') habE
  · by_cases h2 : d + b = e
    · exact five_seq_via_sum A a d e c b e hA1 hS'
        had' hae' hac' hab' hde' hcd'.symm hbd'.symm hce'.symm hbe'.symm hbc'.symm
        ha hd he hc hb hae' hbe' had0 hde0 hec0 hcb0
        (by rw [add_comm]; exact ne_of_add_eq h2 hab'.symm) (ne_of_add_eq' h2 hcd'.symm) habE
    · exact five_seq_via_sum A a c e d b e hA2 hS
        hac' hae' had' hab' hce' hcd' hbc'.symm hde'.symm hbe'.symm hbd'.symm
        ha hc he hd hb hae' hbe' hac0 hce0 hed0 hdb0 h1 h2 habE

/-- Case of 5 elements with exactly one opposite pair `a + b = 0` and no opposite pair in `{c, d, e}`. -/
private lemma five_one_pair {G : Type} [AddCommGroup G] [DecidableEq G] (A : Finset G)
    (a b c d e : G) (hA : A = {a, b, c, d, e})
    (hab' : a ≠ b) (hac' : a ≠ c) (had' : a ≠ d) (hae' : a ≠ e)
    (hbc' : b ≠ c) (hbd' : b ≠ d) (hbe' : b ≠ e)
    (hcd' : c ≠ d) (hce' : c ≠ e) (hde' : d ≠ e)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hab : a + b = 0) (hcd0 : c + d ≠ 0) (hce0 : c + e ≠ 0) (hde0 : d + e ≠ 0) :
    Sequenceable A := by
  set S := a + b + c + d + e
  have hS_eq : S = c + d + e := by simp only [S]; rw [hab, zero_add]
  have hac0 : a + c ≠ 0 := ne_of_add_eq hab hbc'
  have had0 : a + d ≠ 0 := ne_of_add_eq hab hbd'
  have hae0 : a + e ≠ 0 := ne_of_add_eq hab hbe'
  have hbc0 : b + c ≠ 0 := by rw [add_comm]; exact ne_of_add_eq' hab hac'
  have hbd0 : b + d ≠ 0 := by rw [add_comm]; exact ne_of_add_eq' hab had'
  have hbe0 : b + e ≠ 0 := by rw [add_comm]; exact ne_of_add_eq' hab hae'
  have h_end_eq : ∀ u v : G, u + v = 0 → u ≠ v → u ≠ 0 → v ≠ 0 →
      u ≠ c → u ≠ d → u ≠ e → v ≠ c → v ≠ d → v ≠ e →
      u + c ≠ 0 → u + d ≠ 0 → u + e ≠ 0 →
      v + c ≠ 0 → v + d ≠ 0 → v + e ≠ 0 →
      A = {u, v, c, d, e} → S = u → Sequenceable A := by
    intro u v huv huv' hu0 hv0 huc hud hue hvc hvd hve
      huc0 hud0 hue0 hvc0 hvd0 hve0 hAu hSu
    have hsum_cde : c + d + e = u := by rw [← hS_eq, hSu]
    have hde_ne : d + e ≠ u := fun h => hc (by
      have : c + (d + e) = u := by rw [← add_assoc]; exact hsum_cde
      rw [h] at this; exact eq_zero_of_add_eq_self (by rw [add_comm]; exact this.symm))
    have hce_ne : c + e ≠ u := fun h => hd (by
      have : d + (c + e) = u := by rw [← hsum_cde]; abel
      rw [h] at this; exact eq_zero_of_add_eq_self (by rw [add_comm]; exact this.symm))
    by_cases hvcS : v + c = u
    · have hvdS : v + d ≠ u := ne_of_add_eq hvcS hcd'
      have hveS : v + e ≠ u := ne_of_add_eq hvcS hce'
      refine five_seq_via_sum A v d u c e u ?_ ?_
        hvd huv'.symm hvc hve hud.symm hcd'.symm hde' huc hue hce'
        hv0 hd hu0 hc he huv'.symm hue.symm
        hvd0 (by rw [add_comm]; exact hud0) huc0 hce0
        hvdS hce_ne hveS
      · rw [hAu]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
      · have : v + d + u + c + e = (u + v) + (c + d + e) := by abel
        rw [this, huv, zero_add, hsum_cde]
    · by_cases hvdS : v + d = u
      · have hveS : v + e ≠ u := ne_of_add_eq hvdS hde'
        refine five_seq_via_sum A v c u d e u ?_ ?_
          hvc huv'.symm hvd hve huc.symm hcd' hce' hud hue hde'
          hv0 hc hu0 hd he huv'.symm hue.symm
          hvc0 (by rw [add_comm]; exact huc0) hud0 hde0
          hvcS hde_ne hveS
        · rw [hAu]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
        · have : v + c + u + d + e = (u + v) + (c + d + e) := by abel
          rw [this, huv, zero_add, hsum_cde]
      · refine five_seq_via_sum A v c u e d u ?_ ?_
          hvc huv'.symm hve hvd huc.symm hce' hcd' hue hud hde'.symm
          hv0 hc hu0 he hd huv'.symm hud.symm
          hvc0 (by rw [add_comm]; exact huc0) hue0 (by rw [add_comm]; exact hde0)
          hvcS (by rw [add_comm]; exact hde_ne) hvdS
        · rw [hAu]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
        · have : v + c + u + e + d = (u + v) + (c + d + e) := by abel
          rw [this, huv, zero_add, hsum_cde]
  by_cases haS : S = a
  · exact h_end_eq a b hab hab' ha hb hac' had' hae' hbc' hbd' hbe'
      hac0 had0 hae0 hbc0 hbd0 hbe0 hA haS
  · by_cases hbS : S = b
    · refine h_end_eq b a (by rw [add_comm]; exact hab) hab'.symm hb ha hbc' hbd' hbe' hac' had' hae'
        hbc0 hbd0 hbe0 hac0 had0 hae0 ?_ hbS
      rw [hA]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
    · by_cases hS0 : S = 0
      · refine five_seq_via_sum A a c b d e 0 ?_
          (by rw [← hS0]; simp only [S]; abel)
          hac' hab' had' hae' hbc'.symm hcd' hce' hbd' hbe' hde'
          ha hc hb hd he ha he
          hac0 (by rw [add_comm]; exact hbc0) hbd0 hde0
          hac0 hde0 hae0
        rw [hA]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
      · have habS : a + b ≠ S := by rw [hab]; exact Ne.symm hS0
        by_cases hc1 : a + c ≠ S ∧ e + b ≠ S
        · refine five_seq_via_sum A a c d e b S ?_
            (by simp only [S]; abel)
            hac' had' hae' hab' hcd' hce' hbc'.symm hde' hbd'.symm hbe'.symm
            ha hc hd he hb (Ne.symm haS) (Ne.symm hbS)
            hac0 hcd0 hde0 (by rw [add_comm]; exact hbe0) hc1.1 hc1.2 habS
          rw [hA]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
        · by_cases hc2 : a + d ≠ S ∧ c + b ≠ S
          · refine five_seq_via_sum A a d e c b S ?_
              (by simp only [S]; abel)
              had' hae' hac' hab' hde' hcd'.symm hbd'.symm hce'.symm hbe'.symm hbc'.symm
              ha hd he hc hb (Ne.symm haS) (Ne.symm hbS)
              had0 hde0 (by rw [add_comm]; exact hce0) (by rw [add_comm]; exact hbc0) hc2.1 hc2.2 habS
            rw [hA]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
          · have haeS : a + e ≠ S := by
              intro h
              have hacS : a + c ≠ S := ne_of_add_eq h hce'.symm
              have hadS : a + d ≠ S := ne_of_add_eq h hde'.symm
              have hebS : e + b = S := by
                by_contra hne; exact hc1 ⟨hacS, hne⟩
              have hcbS : c + b = S := by
                by_contra hne; exact hc2 ⟨hadS, hne⟩
              exact hce' (add_right_cancel (hcbS.trans hebS.symm))
            have hdbS : d + b ≠ S := by
              intro h
              have hebS : e + b ≠ S := ne_of_add_eq' h hde'
              have hcbS : c + b ≠ S := ne_of_add_eq' h hcd'.symm
              have hacS : a + c = S := by
                by_contra hne; exact hc1 ⟨hne, hebS⟩
              have hadS : a + d = S := by
                by_contra hne; exact hc2 ⟨hne, hcbS⟩
              exact hcd' (add_left_cancel (hacS.trans hadS.symm))
            refine five_seq_via_sum A a e c d b S ?_
              (by simp only [S]; abel)
              hae' hac' had' hab' hce'.symm hde'.symm hbe'.symm hcd' hbc'.symm hbd'.symm
              ha he hc hd hb (Ne.symm haS) (Ne.symm hbS)
              hae0 (by rw [add_comm]; exact hce0) hcd0 (by rw [add_comm]; exact hbd0) haeS hdbS habS
            rw [hA]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)

/-- Case of 5 elements with no opposite pairs at all. -/
private lemma five_zero_pairs {G : Type} [AddCommGroup G] [DecidableEq G] (A : Finset G)
    (a b c d e : G) (hA : A = {a, b, c, d, e})
    (hab' : a ≠ b) (hac' : a ≠ c) (had' : a ≠ d) (hae' : a ≠ e)
    (hbc' : b ≠ c) (hbd' : b ≠ d) (hbe' : b ≠ e)
    (hcd' : c ≠ d) (hce' : c ≠ e) (hde' : d ≠ e)
    (h0 : (0 : G) ∉ A)
    (hno0 : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x + y ≠ 0) : Sequenceable A := by
  set S := a + b + c + d + e
  have hmid : ∀ u v w t y : G, A = {u, v, w, t, y} →
      u ≠ v → u ≠ w → u ≠ t → u ≠ y →
      v ≠ w → v ≠ t → v ≠ y → w ≠ t → w ≠ y → t ≠ y →
      u + v + w + t + y = S → u ≠ S → v ≠ S → w ≠ S → t ≠ S →
      Sequenceable A := by
    intro u v w t y hAu huv huw hut huy hvw hvt hvy hwt hwy hty hSu huS hvS hwS htS
    obtain ⟨q₀, q₁, q₂, q₃, hqset, h01, h02, h03, h12, h13, h23, hs01, hs12, hs23⟩ :=
      four_path_avoid S u v w t huv huw hut hvw hvt hwt
    have hqmem : ∀ x, x ∈ ({q₀, q₁, q₂, q₃} : Finset G) → x ∈ ({u, v, w, t} : Finset G) := by
      intro x hx; rw [← hqset]; exact hx
    have hq_ne_y : ∀ x ∈ ({q₀, q₁, q₂, q₃} : Finset G), x ≠ y := by
      intro x hx
      have := hqmem x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl <;> assumption
    have hq_ne_S : ∀ x ∈ ({q₀, q₁, q₂, q₃} : Finset G), x ≠ S := by
      intro x hx
      have := hqmem x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl <;> assumption
    have hA_eq : A = {q₁, q₀, y, q₃, q₂} := by
      have h1 : ({q₁, q₀, y, q₃, q₂} : Finset G) = insert y {q₀, q₁, q₂, q₃} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
      have h2 : ({u, v, w, t, y} : Finset G) = insert y {u, v, w, t} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
      rw [hAu, h1, h2, hqset]
    have hq_sum : q₁ + q₀ + y + q₃ + q₂ = S := by
      have h1 : ({q₀, q₁, q₂, q₃} : Finset G).sum id = q₀ + q₁ + q₂ + q₃ := by
        simp [Finset.sum_insert, h01, h02, h03, h12, h13, h23]; abel
      have h2 : ({u, v, w, t} : Finset G).sum id = u + v + w + t := by
        simp [Finset.sum_insert, huv, huw, hut, hvw, hvt, hwt]; abel
      have h3 : q₀ + q₁ + q₂ + q₃ = u + v + w + t := by rw [← h1, hqset, h2]
      rw [← hSu]; have : q₁ + q₀ + y + q₃ + q₂ = (q₀ + q₁ + q₂ + q₃) + y := by abel
      rw [this, h3]
    have hm : ∀ x, x ∈ ({q₁, q₀, y, q₃, q₂} : Finset G) → x ∈ A := by
      intro x hx; rw [hA_eq]; exact hx
    exact five_seq_via_sum A q₁ q₀ y q₃ q₂ S hA_eq hq_sum
      h01.symm (hq_ne_y q₁ (by simp)) h13 h12
      (hq_ne_y q₀ (by simp)) h03 h02
      (hq_ne_y q₃ (by simp)).symm (hq_ne_y q₂ (by simp)).symm h23.symm
      (fun h => h0 (h ▸ hm q₁ (by simp)))
      (fun h => h0 (h ▸ hm q₀ (by simp)))
      (fun h => h0 (h ▸ hm y (by simp)))
      (fun h => h0 (h ▸ hm q₃ (by simp)))
      (fun h => h0 (h ▸ hm q₂ (by simp)))
      (hq_ne_S q₁ (by simp)) (hq_ne_S q₂ (by simp))
      (hno0 q₁ (hm q₁ (by simp)) q₀ (hm q₀ (by simp)) h01.symm)
      (hno0 q₀ (hm q₀ (by simp)) y (hm y (by simp)) (hq_ne_y q₀ (by simp)))
      (hno0 y (hm y (by simp)) q₃ (hm q₃ (by simp)) (hq_ne_y q₃ (by simp)).symm)
      (hno0 q₃ (hm q₃ (by simp)) q₂ (hm q₂ (by simp)) h23.symm)
      (by rw [add_comm]; exact hs01) (by rw [add_comm]; exact hs23) hs12
  by_cases haS : a = S
  · refine hmid b c d e a ?_
      hbc' hbd' hbe' hab'.symm hcd' hce' hac'.symm hde' had'.symm hae'.symm
      (by simp only [S]; abel) (haS ▸ hab'.symm) (haS ▸ hac'.symm) (haS ▸ had'.symm) (haS ▸ hae'.symm)
    rw [hA]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
  · by_cases hbS : b = S
    · refine hmid a c d e b ?_
        hac' had' hae' hab' hcd' hce' hbc'.symm hde' hbd'.symm hbe'.symm
        (by simp only [S]; abel) (hbS ▸ hab') (hbS ▸ hbc'.symm) (hbS ▸ hbd'.symm) (hbS ▸ hbe'.symm)
      rw [hA]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
    · by_cases hcS : c = S
      · refine hmid a b d e c ?_
          hab' had' hae' hac' hbd' hbe' hbc' hde' hcd'.symm hce'.symm
          (by simp only [S]; abel) (hcS ▸ hac') (hcS ▸ hbc') (hcS ▸ hcd'.symm) (hcS ▸ hce'.symm)
        rw [hA]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
      · by_cases hdS : d = S
        · refine hmid a b c e d ?_
            hab' hac' hae' had' hbc' hbe' hbd' hce' hcd' hde'.symm
            (by simp only [S]; abel) (hdS ▸ had') (hdS ▸ hbd') (hdS ▸ hcd') (hdS ▸ hde'.symm)
          rw [hA]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
        · exact hmid a b c d e hA
            hab' hac' had' hae' hbc' hbd' hbe' hcd' hce' hde' rfl haS hbS hcS hdS

private lemma card_five {G : Type} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (h0 : (0 : G) ∉ A) (hcard : A.card = 5) : Sequenceable A := by
  by_cases hp1 : ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = 0
  · obtain ⟨a, haA, b, hbA, hab', hab⟩ := hp1
    set B := (A.erase a).erase b
    have hb_in : b ∈ A.erase a := Finset.mem_erase.mpr ⟨hab'.symm, hbA⟩
    have hBcard : B.card = 3 := by
      rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem haA, hcard]
    obtain ⟨c, d, e, hcd', hce', hde', hBeq⟩ := Finset.card_eq_three.mp hBcard
    have hA : A = {a, b, c, d, e} := by
      have h1 : insert b B = A.erase a := Finset.insert_erase hb_in
      have h2 : insert a (A.erase a) = A := Finset.insert_erase haA
      rw [← h2, ← h1, hBeq]
    have hmemB : ∀ x ∈ ({c, d, e} : Finset G), x ≠ a ∧ x ≠ b := by
      intro x hx
      rw [← hBeq] at hx
      exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1⟩
    have hac' : a ≠ c := (hmemB c (by simp)).1.symm
    have had' : a ≠ d := (hmemB d (by simp)).1.symm
    have hae' : a ≠ e := (hmemB e (by simp)).1.symm
    have hbc' : b ≠ c := (hmemB c (by simp)).2.symm
    have hbd' : b ≠ d := (hmemB d (by simp)).2.symm
    have hbe' : b ≠ e := (hmemB e (by simp)).2.symm
    have ha : a ≠ 0 := fun h => h0 (h ▸ haA)
    have hb : b ≠ 0 := fun h => h0 (h ▸ hbA)
    have hc : c ≠ 0 := fun h => h0 (by rw [hA]; simp [h])
    have hd : d ≠ 0 := fun h => h0 (by rw [hA]; simp [h])
    have he : e ≠ 0 := fun h => h0 (by rw [hA]; simp [h])
    by_cases hcd : c + d = 0
    · exact five_two_pairs A a b c d e hA hab' hac' had' hae' hbc' hbd' hbe' hcd' hce' hde'
        ha hb hc hd he hab hcd
    · by_cases hce : c + e = 0
      · refine five_two_pairs A a b c e d ?_
          hab' hac' hae' had' hbc' hbe' hbd' hce' hcd' hde'.symm
          ha hb hc he hd hab hce
        rw [hA]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
      · by_cases hde : d + e = 0
        · refine five_two_pairs A a b d e c ?_
            hab' had' hae' hac' hbd' hbe' hbc' hde' hcd'.symm hce'.symm
            ha hb hd he hc hab hde
          rw [hA]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
        · exact five_one_pair A a b c d e hA hab' hac' had' hae' hbc' hbd' hbe' hcd' hce' hde'
            ha hb hc hd he hab hcd hce hde
  · push Not at hp1
    obtain ⟨a, s1, has1, rfl, hcard4⟩ := Finset.card_eq_succ.mp hcard
    obtain ⟨b, s2, hbs2, rfl, hcard3⟩ := Finset.card_eq_succ.mp hcard4
    obtain ⟨c, d, e, hcd', hce', hde', rfl⟩ := Finset.card_eq_three.mp hcard3
    have hab' : a ≠ b := fun h => has1 (by simp [h])
    have hac' : a ≠ c := fun h => has1 (by simp [h])
    have had' : a ≠ d := fun h => has1 (by simp [h])
    have hae' : a ≠ e := fun h => has1 (by simp [h])
    have hbc' : b ≠ c := fun h => hbs2 (by simp [h])
    have hbd' : b ≠ d := fun h => hbs2 (by simp [h])
    have hbe' : b ≠ e := fun h => hbs2 (by simp [h])
    exact five_zero_pairs {a, b, c, d, e} a b c d e rfl
      hab' hac' had' hae' hbc' hbd' hbe' hcd' hce' hde' h0 hp1

/-- Sets with exactly 6 elements. -/
def H1 : Prop := ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G), (0 : G) ∉ A →
  A.card = 6 → Sequenceable A

/-- Sets with exactly 7 elements. -/
def H2 : Prop := ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G), (0 : G) ∉ A →
  A.card = 7 → Sequenceable A

/-- Sets with exactly 8 elements. -/
def H3 : Prop := ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G), (0 : G) ∉ A →
  A.card = 8 → Sequenceable A

/-- Sets with exactly 9 elements. -/
def H4 : Prop := ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G), (0 : G) ∉ A →
  A.card = 9 → Sequenceable A

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2205_12017_R1.H2 := by
  intro h6 h7 h8 h9 G _ _ A h0 h4 h9'
  interval_cases hcard : A.card
  · exact card_four A h0 hcard
  · exact card_five A h0 hcard
  · exact h6 G A h0 hcard
  · exact h7 G A h0 hcard
  · exact h8 G A h0 hcard
  · exact h9 G A h0 hcard

end OMA.R_arxiv_2205_12017_R1_H2_R1
