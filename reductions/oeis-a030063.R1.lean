import OMAStatements.S_oeis_a030063

-- Reduction oeis-a030063.R1 of A030063: Fermat's Diophantine m-tuple: 1 + the product of any two distinct terms is a square.
-- Credit: @benrhodeland
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- What is proved here (no `sorry`): the finite-set statement is rewritten as an ordered quintuple
-- a < b < c < d < e, and `main` shows that Fujita's regularity theorem (H1) plus the
-- He–Togbé–Ziegler extension analysis (H2) imply the target. The regular-extension expression
-- d+ (x,y,z) = x + y + z + 2xyz + 2rst, with r² = xy+1, s² = xz+1, t² = yz+1, is the one that appears
-- in both hypotheses; that d+ really extends {x,y,z} (x·d+ + 1 = (x·t + r·s)², and the two analogous
-- identities) is elementary and is the first thing any proof of H2 needs.

namespace OMA.R_oeis_a030063_R1

open OMA.S_oeis_a030063

/-- `IsSquare (x*y+1)` is symmetric in `x` and `y`. -/
theorem sq_sym (x y : ℕ) : IsSquare (x * y + 1) ↔ IsSquare (y * x + 1) := by
  simp only [Nat.mul_comm]

/-! ### A Diophantine tuple in increasing order -/

/-- Peel the least element `a` off a finite set: the rest is `s.erase a`, has one element fewer, and
every element of it is `> a`. -/
theorem peel_min (s : Finset ℕ) (a : ℕ) (ha : a ∈ s) (hmin : ∀ y ∈ s, a ≤ y) :
    ∃ t, a ∉ t ∧ s = insert a t ∧ t.card = s.card - 1 ∧ ∀ y ∈ t, a < y := by
  refine ⟨s.erase a, ?_, ?_, ?_, ?_⟩
  · intro h
    exact ((Finset.mem_erase).1 h).1 rfl
  · exact (Finset.insert_erase ha).symm
  · exact Finset.card_erase_of_mem ha
  · intro y hy
    refine lt_of_le_of_ne (hmin y (Finset.mem_of_mem_erase hy)) ?_
    exact Ne.symm (Finset.ne_of_mem_erase hy)

theorem exists_least (s : Finset ℕ) (h : s.Nonempty) :
    ∃ a, a ∈ s ∧ ∀ y ∈ s, a ≤ y :=
  ⟨s.min' h, Finset.min'_mem s h, fun y hy => s.min'_le y hy⟩

/-- Peel the least element off a Diophantine `(n+1)`-tuple (positivity and the pairwise square
property pass to the remaining `n`-tuple). -/
theorem peel_dtuple (s : Finset ℕ) (m : ℕ) (hcard : s.card = m + 1) (hpos : ∀ x ∈ s, 0 < x)
    (hsq : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → IsSquare (x * y + 1)) :
    ∃ a t, a ∈ s ∧ a ∉ t ∧ s = insert a t ∧ t.card = m ∧ (∀ y ∈ t, a < y) ∧ (∀ x ∈ t, 0 < x) ∧
      (∀ x ∈ t, ∀ y ∈ t, x ≠ y → IsSquare (x * y + 1)) := by
  have hne : s.Nonempty := Finset.card_pos.mp (by omega : 0 < s.card)
  obtain ⟨a, ha, hmin⟩ := exists_least s hne
  obtain ⟨t, hat, hst, htcard, hgt⟩ := peel_min s a ha hmin
  have subts : t ⊆ s := by rw [hst]; exact Finset.subset_insert a t
  refine ⟨a, t, ha, hat, hst, ?_, hgt, ?_, ?_⟩
  · omega
  · exact fun x hx => hpos x (Finset.mem_of_subset subts hx)
  · exact fun x hx y hy hne' =>
      hsq x (Finset.mem_of_subset subts hx) y (Finset.mem_of_subset subts hy) hne'

/-- A Diophantine quintuple can be written in increasing order `a < b < c < d < e`, and then all ten
products `xy + 1` are squares. -/
theorem ordered_five (s : Finset ℕ) (h : IsDiophantineFiveTuple s) :
    ∃ a b c d e : ℕ,
      0 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < e ∧
      IsSquare (a * b + 1) ∧ IsSquare (a * c + 1) ∧ IsSquare (a * d + 1) ∧ IsSquare (a * e + 1) ∧
        IsSquare (b * c + 1) ∧ IsSquare (b * d + 1) ∧ IsSquare (b * e + 1) ∧
        IsSquare (c * d + 1) ∧ IsSquare (c * e + 1) ∧ IsSquare (d * e + 1) := by
  obtain ⟨h5, hpos5, hsq5⟩ := h
  obtain ⟨a, s1, ha1, hna1, hsa1, k1, hgt1, hpos1, hsq1⟩ := peel_dtuple s 4 h5 hpos5 hsq5
  obtain ⟨b, s2, hb2, hna2, hsb2, k2, hgt2, hpos2, hsq2⟩ := peel_dtuple s1 3 k1 hpos1 hsq1
  obtain ⟨c, s3, hc3, hna3, hsc3, k3, hgt3, hpos3, hsq3⟩ := peel_dtuple s2 2 k2 hpos2 hsq2
  obtain ⟨d, s4, hd4, hna4, hsd4, k4, hgt4, hpos4, hsq4⟩ := peel_dtuple s3 1 k3 hpos3 hsq3
  obtain ⟨e, rhe⟩ : ∃ e, s4 = {e} := Finset.card_eq_one.mp (by simpa using k4)
  have sub1 : s1 ⊆ s := by rw [hsa1]; exact Finset.subset_insert a s1
  have sub2 : s2 ⊆ s1 := by rw [hsb2]; exact Finset.subset_insert b s2
  have sub3 : s3 ⊆ s2 := by rw [hsc3]; exact Finset.subset_insert c s3
  have sub4 : s4 ⊆ s3 := by rw [hsd4]; exact Finset.subset_insert d s4
  have hb1 : b ∈ s1 := by rw [hsb2]; exact Finset.mem_insert_self b s2
  have hc2 : c ∈ s2 := by rw [hsc3]; exact Finset.mem_insert_self c s3
  have hd3 : d ∈ s3 := by rw [hsd4]; exact Finset.mem_insert_self d s4
  have he4 : e ∈ s4 := rhe ▸ Finset.mem_singleton.mpr rfl
  have hc1 : c ∈ s1 := Finset.mem_of_subset sub2 hc2
  have hd2 : d ∈ s2 := Finset.mem_of_subset sub3 hd3
  have hd1 : d ∈ s1 := Finset.mem_of_subset sub2 hd2
  have he3 : e ∈ s3 := Finset.mem_of_subset sub4 he4
  have he2 : e ∈ s2 := Finset.mem_of_subset sub3 he3
  have he1 : e ∈ s1 := Finset.mem_of_subset sub2 he2
  have hes : e ∈ s := Finset.mem_of_subset sub1 he1
  have hcs : c ∈ s := Finset.mem_of_subset sub1 hc1
  have hds : d ∈ s := Finset.mem_of_subset sub1 hd1
  have hbs : b ∈ s := Finset.mem_of_subset sub1 hb1
  have hab : a < b := hgt1 b hb1
  have hac : a < c := hgt1 c hc1
  have had : a < d := hgt1 d hd1
  have hae : a < e := hgt1 e he1
  have hbc : b < c := hgt2 c hc2
  have hbd : b < d := hgt2 d hd2
  have hbe : b < e := hgt2 e he2
  have hcd : c < d := hgt3 d hd3
  have hce : c < e := hgt3 e he3
  have hde : d < e := hgt4 e he4
  refine ⟨a, b, c, d, e, hpos5 a ha1, hab, hbc, hcd, hde,
    hsq5 a ha1 b hbs (by omega), hsq5 a ha1 c hcs (by omega), hsq5 a ha1 d hds (by omega),
    hsq5 a ha1 e hes (by omega), hsq1 b hb1 c hc1 (by omega), hsq1 b hb1 d hd1 (by omega),
    hsq1 b hb1 e he1 (by omega), hsq2 c hc2 d hd2 (by omega), hsq2 c hc2 e he2 (by omega),
    hsq3 d hd3 e he3 (by omega)⟩

/-! ### The two published inputs -/

/-- `H1` — Fujita, "Any Diophantine quintuple contains a regular Diophantine quadruple", J. Number
Theory 129 (2009), 1678–1697, DOI 10.1016/j.jnt.2009.01.001 (Theorem 1). A *regular* quadruple is one
whose largest element is
`d+ (x,y,z) = x + y + z + 2xyz + 2rst`, where `r² = xy+1`, `s² = xz+1`, `t² = yz+1`. The five
disjuncts say that one of the five four-element subsets of the quintuple is regular. -/
def H1 : Prop :=
  ∀ a b c d e : ℕ,
    0 < a → a < b → b < c → c < d → d < e →
    IsSquare (a * b + 1) → IsSquare (a * c + 1) → IsSquare (a * d + 1) → IsSquare (a * e + 1) →
      IsSquare (b * c + 1) → IsSquare (b * d + 1) → IsSquare (b * e + 1) →
      IsSquare (c * d + 1) → IsSquare (c * e + 1) → IsSquare (d * e + 1) →
      (∃ r s t : ℕ, r * r = a * b + 1 ∧ s * s = a * c + 1 ∧ t * t = b * c + 1 ∧
        d = a + b + c + 2 * a * b * c + 2 * r * s * t) ∨
        (∃ r s t : ℕ, r * r = a * b + 1 ∧ s * s = a * c + 1 ∧ t * t = b * c + 1 ∧
          e = a + b + c + 2 * a * b * c + 2 * r * s * t) ∨
        (∃ r s t : ℕ, r * r = a * b + 1 ∧ s * s = a * d + 1 ∧ t * t = b * d + 1 ∧
          e = a + b + d + 2 * a * b * d + 2 * r * s * t) ∨
        (∃ r s t : ℕ, r * r = a * c + 1 ∧ s * s = a * d + 1 ∧ t * t = c * d + 1 ∧
          e = a + c + d + 2 * a * c * d + 2 * r * s * t) ∨
        (∃ r s t : ℕ, r * r = b * c + 1 ∧ s * s = b * d + 1 ∧ t * t = c * d + 1 ∧
          e = b + c + d + 2 * b * c * d + 2 * r * s * t)

/-- `H2` — the extension analysis of He–Togbé–Ziegler, "There is no Diophantine quintuple", Trans.
Amer. Math. Soc. 371 (2019), 6665–6709, DOI 10.1090/tran/7573 (arXiv:1610.04020; Theorem 1 with §6–§8: an extension of the regular quadruple must satisfy two
simultaneous Pell systems, its index is trapped between the Lucas sequences
`G_m = V_m(2ab+2ac+2bc+4, 1)` and `H_n`, linear forms in logarithms (Matveev, together with the
Pell-unit facts `ε = z + y√v`, `ζ = t + w√u`) cut the range down, a Baker–Davenport / continued-fraction
argument (their Lemma 13) finishes it, and Lemma 16 plus §8 exclude the remaining small cases).
Read off their Theorem 1, that is what H2 says: a regular Diophantine quadruple has no extension. -/
def H2 : Prop :=
  ∀ x y z w r s t : ℕ,
    0 < x → x < y → y < z → z < w →
    r * r = x * y + 1 → s * s = x * z + 1 → t * t = y * z + 1 →
      w = x + y + z + 2 * x * y * z + 2 * r * s * t →
      IsSquare (x * w + 1) → IsSquare (y * w + 1) → IsSquare (z * w + 1) →
      ¬ ∃ u : ℕ, IsSquare (u * x + 1) ∧ IsSquare (u * y + 1) ∧ IsSquare (u * z + 1) ∧
        IsSquare (u * w + 1) ∧ u ≠ x ∧ u ≠ y ∧ u ≠ z ∧ u ≠ w

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a030063.main := by
  intro h1 h2 hq
  obtain ⟨s, hs⟩ := hq
  obtain ⟨a, b, c, d, e, ha, hab, hbc, hcd, hde, hab1, hac1, had1, hae1, hbc1, hbd1, hbe1, hcd1,
    hce1, hde1⟩ := ordered_five s hs
  rcases h1 a b c d e ha hab hbc hcd hde hab1 hac1 had1 hae1 hbc1 hbd1 hbe1 hcd1 hce1 hde1 with
    ⟨r, s₁, t₁, hr, hs, ht, hw⟩ | ⟨r, s₁, t₁, hr, hs, ht, hw⟩ | ⟨r, s₁, t₁, hr, hs, ht, hw⟩ |
      ⟨r, s₁, t₁, hr, hs, ht, hw⟩ | ⟨r, s₁, t₁, hr, hs, ht, hw⟩
  · exact h2 a b c d r s₁ t₁ ha hab hbc hcd hr hs ht hw had1 hbd1 hcd1 ⟨e,
      (sq_sym e a).mpr hae1, (sq_sym e b).mpr hbe1, (sq_sym e c).mpr hce1, (sq_sym e d).mpr hde1,
      by omega, by omega, by omega, by omega⟩
  · exact h2 a b c e r s₁ t₁ ha hab hbc (by omega) hr hs ht hw hae1 hbe1 hce1 ⟨d,
      (sq_sym d a).mpr had1, (sq_sym d b).mpr hbd1, (sq_sym d c).mpr hcd1, hde1,
      by omega, by omega, by omega, by omega⟩
  · exact h2 a b d e r s₁ t₁ ha hab (by omega) hde hr hs ht hw hae1 hbe1 hde1 ⟨c,
      (sq_sym c a).mpr hac1, (sq_sym c b).mpr hbc1, hcd1, hce1, by omega, by omega, by omega,
      by omega⟩
  · exact h2 a c d e r s₁ t₁ ha (by omega) hcd hde hr hs ht hw hae1 hce1 hde1 ⟨b,
      (sq_sym b a).mpr hab1, hbc1, hbd1, hbe1, by omega, by omega, by omega, by omega⟩
  · exact h2 b c d e r s₁ t₁ (by omega) hbc hcd hde hr hs ht hw hbe1 hce1 hde1 ⟨a, hab1, hac1, had1,
      hae1, by omega, by omega, by omega, by omega⟩

end OMA.R_oeis_a030063_R1
