import OMAStatements.S_arxiv_2107_05744

/-!
# Size-p Sidon sets in F_p^2 from a large arc (Ball-Lavrauw, Voloch)

H1 is Segre's theorem (B. Segre 1955; S. Ball and M. Lavrauw, Arcs in finite projective spaces,
EMS Surv. Math. Sci. 2019, Section 3), affine form for q = p: every p-arc lies on a conic.
H2 is the theorem of S. Ball and M. Lavrauw, Planar arcs, J. Combin. Theory Ser. A 160 (2018),
arXiv 1705.10940: for p prime, an arc of PG(2,p) with at least p - sqrt(p) + 7/2 points lies on a
conic. It is stated here in affine form, with the size bound squared: (2p + 7 - 2|A|)^2 <= 4p,
and only for p >= 13 (smaller p cannot meet the bound).
H4 is the theorem of J. F. Voloch, Arcs in projective planes over prime fields, J. Geom. 38 (1990)
198-200 (Ball-Lavrauw survey, Theorem 52): for p prime, an arc of PG(2,p) with more than
44p/45 + 8/9 points lies on a conic; affine form, size bound 45|A| > 44p + 40.
H3 says every size-p Sidon set contains an arc A that is all of S or has the H2 size or the H4 size.
Voloch's bound is the smaller one for p >= 1783, Ball-Lavrauw's below that, so H3 with the
disjunction is strictly weaker than with either bound alone. It is strictly weaker than H2 of R1 (no three collinear points of S, i.e. A = S), which implies
it at once; so H3 asks only that the collinear triples of S can be destroyed by deleting at most
about min(sqrt(p) - 7/2, p/45 - 8/9) points. Tested: every size-p Sidon set for p <= 17 is affinely a parabola
(exhaustive search), so H3 holds there with A = S.
Main: p = 2 is vacuous and p = 3 is a finite check. If A = S, the conic from H1 is parabolic
(free direction) or central (two antipodal pairs with equal sums). Otherwise p >= 13 and H2 or H4
puts A on a conic. A central conic holds two antipodal pairs of A. A parabola holding A: any point of
S off it repeats a difference with A at all but 4k shifts (k = p - |A|), so S lies on the
parabola, is an arc, and has a free direction.
-/

namespace OMA.R_arxiv_2107_05744_R2
open OMA.S_arxiv_2107_05744

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ S : Finset (ZMod p × ZMod p), S.card = p →
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
      (x.1 - z.1) * (y.2 - z.2) ≠ (y.1 - z.1) * (x.2 - z.2)) →
    ∃ a b c d e f : ZMod p, ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0) ∧
      ∀ s ∈ S, a * s.1 ^ 2 + b * s.1 * s.2 + c * s.2 ^ 2 + d * s.1 + e * s.2 + f = 0

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 13 ≤ p → ∀ A : Finset (ZMod p × ZMod p), A.card ≤ p →
    (2 * p + 7 - 2 * A.card) ^ 2 ≤ 4 * p →
    (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
      (x.1 - z.1) * (y.2 - z.2) ≠ (y.1 - z.1) * (x.2 - z.2)) →
    ∃ a b c d e f : ZMod p, ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0) ∧
      ∀ s ∈ A, a * s.1 ^ 2 + b * s.1 * s.2 + c * s.2 ^ 2 + d * s.1 + e * s.2 + f = 0

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ S : Finset (GroupPoints p), S.card = p → IsSidon S →
    ∃ A ⊆ S, (A = S ∨ (2 * p + 7 - 2 * A.card) ^ 2 ≤ 4 * p ∨ 44 * p + 40 < 45 * A.card) ∧
      ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
        (x.1 - z.1) * (y.2 - z.2) ≠ (y.1 - z.1) * (x.2 - z.2)

def H4 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ A : Finset (ZMod p × ZMod p), 44 * p + 40 < 45 * A.card →
    (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
      (x.1 - z.1) * (y.2 - z.2) ≠ (y.1 - z.1) * (x.2 - z.2)) →
    ∃ a b c d e f : ZMod p, ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0) ∧
      ∀ s ∈ A, a * s.1 ^ 2 + b * s.1 * s.2 + c * s.2 ^ 2 + d * s.1 + e * s.2 + f = 0

/-- A free direction gives the subgroup. -/
lemma of_free (p : ℕ) (hp : p.Prime) (S : Finset (GroupPoints p)) (hS : S.card = p)
    (hSid : IsSidon S) (v : GroupPoints p) (hv : v ≠ 0)
    (hfree : ∀ c : ZMod p, c ≠ 0 → ¬ ∃ x ∈ S, ∃ y ∈ S, c • v = x - y) :
    ∃ H : AddSubgroup (GroupPoints p),
      (H : Set (GroupPoints p)) = missingDifferences S ∧ Nat.card H = p := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  -- the line map
  have hinj : Function.Injective (fun c : ZMod p => c • v) := by
    intro a b hab
    by_contra hne
    have : (a - b) • v = 0 := by simp only at hab; rw [sub_smul, hab, sub_self]
    rcases smul_eq_zero.mp this with h | h
    · exact hne (sub_eq_zero.mp h)
    · exact hv h
  let L : Submodule (ZMod p) (GroupPoints p) := Submodule.span (ZMod p) {v}
  refine ⟨L.toAddSubgroup, ?_, ?_⟩
  · -- set equality
    have hmemL : ∀ t, t ∈ L ↔ ∃ c : ZMod p, c • v = t := fun t => Submodule.mem_span_singleton
    -- differences finset
    let P := (S ×ˢ S).filter (fun q : GroupPoints p × GroupPoints p => q.1 ≠ q.2)
    let D := P.image (fun q => q.1 - q.2)
    have hDinj : Set.InjOn (fun q : GroupPoints p × GroupPoints p => q.1 - q.2) P := by
      intro q hq r hr hqr
      simp only [P, Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hq hr
      have hqr' : q.1 - q.2 = r.1 - r.2 := hqr
      have hsum : q.1 + r.2 = r.1 + q.2 := by
        have h3 : q.1 = r.1 - r.2 + q.2 := by rw [← hqr']; abel
        rw [h3]; abel
      rcases hSid q.1 hq.1.1 r.2 hr.1.2 r.1 hr.1.1 q.2 hq.1.2 hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2.symm
      · exact absurd h1 hq.2
    have hPcard : P.card = p * p - p := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := S ×ˢ S) (fun q : GroupPoints p × GroupPoints p => q.1 ≠ q.2)
      have h2 : ((S ×ˢ S).filter (fun q : GroupPoints p × GroupPoints p => ¬ q.1 ≠ q.2)).card = p := by
        refine Eq.trans ?_ hS
        apply Finset.card_bij (fun q _ => q.1)
        · intro q hq; simp at hq; exact hq.1.1
        · intro q hq r hr h; simp at hq hr; exact Prod.ext h (by rw [← hq.2, ← hr.2, h])
        · intro x hx; exact ⟨(x, x), by simp [hx], rfl⟩
      rw [h2, Finset.card_product, hS] at h1
      show ((S ×ˢ S).filter (fun q : GroupPoints p × GroupPoints p => q.1 ≠ q.2)).card = p * p - p
      omega
    have hDcard : D.card = p * p - p := by rw [Finset.card_image_of_injOn hDinj, hPcard]
    let Lnz := (Finset.univ.filter (fun c : ZMod p => c ≠ 0)).image (fun c => c • v)
    have hLcard : Lnz.card = p - 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.filter_ne' , Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card]
    have hD0 : (0 : GroupPoints p) ∉ D := by
      simp only [D, P, Finset.mem_image, Finset.mem_filter, Finset.mem_product, not_exists, not_and]
      intro q hq hq0; exact hq.2 (sub_eq_zero.mp hq0)
    have hL0 : (0 : GroupPoints p) ∉ Lnz := by
      simp only [Lnz, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
      intro c hc h0
      exact hc (by have := hinj (a₁ := c) (a₂ := 0) (by simp only [zero_smul]; exact h0); exact this)
    have hDL : Disjoint D Lnz := by
      rw [Finset.disjoint_left]
      intro t htD htL
      simp only [Lnz, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at htL
      obtain ⟨c, hc, rfl⟩ := htL
      simp only [D, P, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at htD
      obtain ⟨q, hq, hqe⟩ := htD
      exact hfree c hc ⟨q.1, hq.1.1, q.2, hq.1.2, hqe.symm⟩
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hunion : D ∪ Lnz ∪ {0} = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hDL, hDcard, hLcard,
        Finset.card_singleton, Fintype.card_prod, ZMod.card]
      · have : p ≤ p * p := Nat.le_mul_of_pos_left p (by omega)
        zify [this, hp1]; ring
      · rw [Finset.disjoint_singleton_right]; simp [hD0, hL0]
    ext t
    simp only [Submodule.coe_toAddSubgroup, SetLike.mem_coe, missingDifferences, Set.mem_ofPred_eq]
    constructor
    · intro ht
      rcases (hmemL t).mp ht with ⟨c, rfl⟩
      by_cases hc : c = 0
      · left; simp [hc]
      · right; exact hfree c hc
    · rintro (h0 | hnd)
      · rw [h0]; exact L.zero_mem
      · have htu : t ∈ D ∪ Lnz ∪ {0} := hunion ▸ Finset.mem_univ t
        simp only [Finset.mem_union, Finset.mem_singleton] at htu
        rcases htu with (htD | htL) | ht0
        · exfalso; apply hnd
          simp only [D, P, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at htD
          obtain ⟨q, hq, hqe⟩ := htD
          exact ⟨q.1, hq.1.1, q.2, hq.1.2, hqe.symm⟩
        · simp only [Lnz, Finset.mem_image] at htL
          obtain ⟨c, _, rfl⟩ := htL
          exact (hmemL _).mpr ⟨c, rfl⟩
        · rw [ht0]; exact L.zero_mem
  · -- card
    have hset : ((L.toAddSubgroup : Set (GroupPoints p))) = Set.range (fun c : ZMod p => c • v) := by
      ext t
      simp [L, Submodule.mem_span_singleton]
    rw [show Nat.card L.toAddSubgroup = Nat.card (Set.range fun c : ZMod p => c • v) from
      Nat.card_congr (Equiv.setCongr hset), Nat.card_range_of_injective hinj, Nat.card_zmod]


lemma two_vacuous (S : Finset (GroupPoints 2)) (hS : S.card = 2) : ¬ IsSidon S := by
  intro hSid
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hS
  have h2 : ∀ u : GroupPoints 2, u + u = 0 := by decide
  rcases hSid x (by simp) x (by simp) y (by simp) y (by simp) (by rw [h2, h2]) with h | h
  · exact hxy h.1
  · exact hxy h.1

lemma three_free_aux : ∀ a b c : ZMod 3 × ZMod 3, a ≠ b → a ≠ c → b ≠ c → a + b ≠ c + c →
    a + b + c ≠ 0 ∧ ∀ k : ZMod 3, k ≠ 0 → ∀ x ∈ [a, b, c], ∀ y ∈ [a, b, c],
      k • (a + b + c) ≠ x - y := by
  intro a b c hab hac hbc hs
  have h30 : (3 : ZMod 3 × ZMod 3) = 0 := by decide
  have hv : a + b + c ≠ 0 := by
    intro h; apply hs; linear_combination h - c * h30
  refine ⟨hv, ?_⟩
  intro k hk x hx y hy he
  have hk' : k • (a + b + c) = a + b + c ∨ k • (a + b + c) = -(a + b + c) := by
    fin_cases k
    · exact absurd rfl hk
    · left; exact one_smul _ _
    · right
      change (2 : ZMod 3) • (a + b + c) = -(a + b + c)
      rw [two_smul]; linear_combination (a + b + c) * h30
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hk' with h | h <;> rw [h] at he <;>
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy] at he
  · exact hv (by linear_combination he)
  · exact hbc (by linear_combination (-1 : ZMod 3 × ZMod 3) * he + b * h30)
  · exact hbc (by linear_combination -(-1 : ZMod 3 × ZMod 3) * he - c * h30)
  · exact hac (by linear_combination (-1 : ZMod 3 × ZMod 3) * he + a * h30)
  · exact hv (by linear_combination he)
  · exact hac (by linear_combination -(-1 : ZMod 3 × ZMod 3) * he - c * h30)
  · exact hab (by linear_combination (-1 : ZMod 3 × ZMod 3) * he + a * h30)
  · exact hab (by linear_combination -(-1 : ZMod 3 × ZMod 3) * he - b * h30)
  · exact hv (by linear_combination he)
  · exact hv (by linear_combination -he)
  · exact hac (by linear_combination (1 : ZMod 3 × ZMod 3) * he + a * h30)
  · exact hab (by linear_combination (1 : ZMod 3 × ZMod 3) * he + a * h30)
  · exact hbc (by linear_combination (1 : ZMod 3 × ZMod 3) * he + b * h30)
  · exact hv (by linear_combination -he)
  · exact hab (by linear_combination -(1 : ZMod 3 × ZMod 3) * he - b * h30)
  · exact hbc (by linear_combination -(1 : ZMod 3 × ZMod 3) * he - c * h30)
  · exact hac (by linear_combination -(1 : ZMod 3 × ZMod 3) * he - c * h30)
  · exact hv (by linear_combination -he)
lemma three_free (S : Finset (GroupPoints 3)) (hS : S.card = 3) (hSid : IsSidon S) :
    ∃ v : GroupPoints 3, v ≠ 0 ∧ ∀ c : ZMod 3, c ≠ 0 → ¬ ∃ x ∈ S, ∃ y ∈ S, c • v = x - y := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hS
  have hcol : a + b ≠ c + c := by
    intro h
    rcases hSid a (by simp) b (by simp) c (by simp) c (by simp) h with h' | h'
    · exact hac h'.1
    · exact hac h'.1
  obtain ⟨hv, hk⟩ := three_free_aux a b c hab hac hbc hcol
  refine ⟨a + b + c, hv, fun k hk0 => ?_⟩
  rintro ⟨x, hx, y, hy, hxy⟩
  have hx' : x ∈ [a, b, c] := by simpa using hx
  have hy' : y ∈ [a, b, c] := by simpa using hy
  exact hk k hk0 x hx' y hy' hxy

lemma linear_case (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (S : Finset (GroupPoints p)) (hS : S.card = p)
    (hnc : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
      (x.1 - z.1) * (y.2 - z.2) ≠ (y.1 - z.1) * (x.2 - z.2))
    (d e f : ZMod p) (hne : ¬ (d = 0 ∧ e = 0 ∧ f = 0))
    (hQ : ∀ s ∈ S, d * s.1 + e * s.2 + f = 0) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have h3 : 2 < S.card := by omega
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp h3
  have ex := hQ x hx
  have ey := hQ y hy
  have ez := hQ z hz
  have hA : d * (x.1 - z.1) + e * (x.2 - z.2) = 0 := by linear_combination ex - ez
  have hB : d * (y.1 - z.1) + e * (y.2 - z.2) = 0 := by linear_combination ey - ez
  apply hnc x hx y hy z hz hxy hxz hyz
  have hde : d ≠ 0 ∨ e ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨rfl, rfl⟩ := h
    exact hne ⟨rfl, rfl, by simpa using ex⟩
  rcases hde with hd | he
  · apply mul_left_cancel₀ hd
    linear_combination (y.2 - z.2) * hA - (x.2 - z.2) * hB
  · apply mul_left_cancel₀ he
    linear_combination (x.1 - z.1) * hB - (y.1 - z.1) * hA

lemma parabolic_core (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (S : Finset (GroupPoints p))
    (hS : S.card = p)
    (hnc : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
      (x.1 - z.1) * (y.2 - z.2) ≠ (y.1 - z.1) * (x.2 - z.2))
    (α β μ d e f : ZMod p) (hαβ : ¬ (α = 0 ∧ β = 0)) (hμ : μ ≠ 0)
    (hQ : ∀ s ∈ S, μ * (α * s.1 + β * s.2) ^ 2 + d * s.1 + e * s.2 + f = 0) :
    ∃ v : GroupPoints p, v ≠ 0 ∧ ∀ k : ZMod p, k ≠ 0 → ¬ ∃ x ∈ S, ∃ y ∈ S, k • v = x - y := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  by_cases hD : d * β - e * α = 0
  · exfalso
    obtain ⟨l, hdl, hel⟩ : ∃ l : ZMod p, d = l * α ∧ e = l * β := by
      by_cases hα : α = 0
      · have hβ : β ≠ 0 := fun h => hαβ ⟨hα, h⟩
        refine ⟨e / β, ?_, (div_mul_cancel₀ e hβ).symm⟩
        subst hα
        have : d * β = 0 := by linear_combination hD
        rcases mul_eq_zero.mp this with h | h
        · simp [h]
        · exact absurd h hβ
      · refine ⟨d / α, (div_mul_cancel₀ d hα).symm, ?_⟩
        rw [div_mul_eq_mul_div, eq_div_iff hα]
        linear_combination -hD
    let L : GroupPoints p → ZMod p := fun s => α * s.1 + β * s.2
    have hroot : ∀ s ∈ S, μ * L s ^ 2 + l * L s + f = 0 := by
      intro s hs
      have := hQ s hs
      rw [hdl, hel] at this
      simp only [L]
      linear_combination this
    have hT : (S.image L).card ≤ 2 := by
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨t1, t2, t3, h1, h2, h3, h12, h13, h23⟩ := Finset.two_lt_card_iff.mp hlt
      simp only [Finset.mem_image] at h1 h2 h3
      obtain ⟨s1, hs1, rfl⟩ := h1
      obtain ⟨s2, hs2, rfl⟩ := h2
      obtain ⟨s3, hs3, rfl⟩ := h3
      have r1 := hroot s1 hs1
      have r2 := hroot s2 hs2
      have r3 := hroot s3 hs3
      have e12 : μ * (L s1 + L s2) + l = 0 :=
        mul_left_cancel₀ (sub_ne_zero.mpr h12) (by linear_combination r1 - r2)
      have e13 : μ * (L s1 + L s3) + l = 0 :=
        mul_left_cancel₀ (sub_ne_zero.mpr h13) (by linear_combination r1 - r3)
      have e23 : μ * (L s2 - L s3) = 0 := by linear_combination e12 - e13
      rcases mul_eq_zero.mp e23 with h | h
      · exact hμ h
      · exact h23 (sub_eq_zero.mp h)
    obtain ⟨t0, -, ht0⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := S)
      (t := S.image L) (f := L) (n := 2) (fun s hs => Finset.mem_image_of_mem L hs)
      (by rw [hS]; omega)
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp ht0
    rw [Finset.mem_filter] at hx hy hz
    apply hnc x hx.1 y hy.1 z hz.1 hxy hxz hyz
    have hxz' : α * (x.1 - z.1) + β * (x.2 - z.2) = 0 := by
      have := hx.2.trans hz.2.symm
      simp only [L] at this
      linear_combination this
    have hyz' : α * (y.1 - z.1) + β * (y.2 - z.2) = 0 := by
      have := hy.2.trans hz.2.symm
      simp only [L] at this
      linear_combination this
    by_cases hβ : β = 0
    · have hα : α ≠ 0 := fun h => hαβ ⟨h, hβ⟩
      apply mul_left_cancel₀ hα
      linear_combination (y.2 - z.2) * hxz' - (x.2 - z.2) * hyz'
    · apply mul_left_cancel₀ hβ
      linear_combination (x.1 - z.1) * hyz' - (y.1 - z.1) * hxz'
  · refine ⟨(β, -α), ?_, ?_⟩
    · intro h
      apply hαβ
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp at h1 h2
      exact ⟨h2, h1⟩
    · rintro k hk ⟨⟨x1, x2⟩, hx, ⟨y1, y2⟩, hy, hxy⟩
      simp only [Prod.smul_mk, Prod.mk_sub_mk, Prod.mk.injEq, smul_eq_mul] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have hqx := hQ _ hx
      have hqy := hQ _ hy
      simp only at hqx hqy
      have hk0 : k * (d * β - e * α) = 0 := by
        have ex1 : x1 = y1 + k * β := by linear_combination -h1
        have ex2 : x2 = y2 + k * -α := by linear_combination -h2
        subst ex1 ex2
        linear_combination hqx - hqy
      exact hk ((mul_eq_zero.mp hk0).resolve_right hD)

lemma parabolic_case (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (S : Finset (GroupPoints p)) (hS : S.card = p)
    (hnc : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
      (x.1 - z.1) * (y.2 - z.2) ≠ (y.1 - z.1) * (x.2 - z.2))
    (a b c d e f : ZMod p) (habc : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) (hdisc : b ^ 2 = 4 * a * c)
    (hQ : ∀ s ∈ S, a * s.1 ^ 2 + b * s.1 * s.2 + c * s.2 ^ 2 + d * s.1 + e * s.2 + f = 0) :
    ∃ v : GroupPoints p, v ≠ 0 ∧ ∀ k : ZMod p, k ≠ 0 → ¬ ∃ x ∈ S, ∃ y ∈ S, k • v = x - y := by
  have : Fact p.Prime := ⟨hp⟩
  have h4 : (4 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((4 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 4 p).mp h')
    omega
  have h2 : (2 : ZMod p) ≠ 0 := fun h => h4 (by linear_combination 2 * h)
  by_cases ha : a = 0
  · subst ha
    have hb : b = 0 := by
      have : b ^ 2 = 0 := by rw [hdisc]; ring
      simpa using this
    subst hb
    have hc : c ≠ 0 := fun h => habc ⟨rfl, rfl, h⟩
    exact parabolic_core p hp h5 S hS hnc 0 1 c d e f (by simp) hc
      (fun s hs => by have := hQ s hs; linear_combination this)
  · have h4a : (4 : ZMod p) * a ≠ 0 := mul_ne_zero h4 ha
    refine parabolic_core p hp h5 S hS hnc (2 * a) b (4 * a)⁻¹ d e f
      (fun h => ha ((mul_eq_zero.mp h.1).resolve_left h2)) (inv_ne_zero h4a) ?_
    intro s hs
    have key : (4 * a)⁻¹ * (2 * a * s.1 + b * s.2) ^ 2 = a * s.1 ^ 2 + b * s.1 * s.2 + c * s.2 ^ 2 := by
      rw [inv_mul_eq_iff_eq_mul₀ h4a]
      linear_combination s.2 ^ 2 * hdisc
    rw [key]
    exact hQ s hs

lemma cc_par {K : Type*} [Field K] (a b c u1 u2 w1 w2 : K) (hΔ : 4*a*c - b^2 ≠ 0)
    (hq : a*w1^2 + b*w1*w2 + c*w2^2 = 0)
    (hβ : 2*a*u1*w1 + b*(u1*w2 + u2*w1) + 2*c*u2*w2 = 0) : u1*w2 = u2*w1 := by
  by_contra hD
  have hD' : u1*w2 - u2*w1 ≠ 0 := sub_ne_zero.mpr hD
  have hr1 : (u1*w2 - u2*w1) * (2*a*w1 + b*w2) = 0 := by linear_combination w2 * hβ - 2*u2 * hq
  have hr2 : (u1*w2 - u2*w1) * (b*w1 + 2*c*w2) = 0 := by linear_combination -w1 * hβ + 2*u1 * hq
  have e1 := (mul_eq_zero.mp hr1).resolve_left hD'
  have e2 := (mul_eq_zero.mp hr2).resolve_left hD'
  have f1 : (4*a*c - b^2) * w1 = 0 := by linear_combination 2*c*e1 - b*e2
  have f2 : (4*a*c - b^2) * w2 = 0 := by linear_combination 2*a*e2 - b*e1
  have g1 := (mul_eq_zero.mp f1).resolve_left hΔ
  have g2 := (mul_eq_zero.mp f2).resolve_left hΔ
  exact hD (by rw [g1, g2]; ring)

lemma cc_iso {K : Type*} [Field K] (a b c u1 u2 w1 w2 : K) (hD : u1*w2 = u2*w1)
    (hq : a*w1^2 + b*w1*w2 + c*w2^2 = 0) (hw : w1 ≠ 0 ∨ w2 ≠ 0) :
    a*u1^2 + b*u1*u2 + c*u2^2 = 0 := by
  have h1 : (a*u1^2 + b*u1*u2 + c*u2^2) * w1^2 = 0 := by
    linear_combination u1^2 * hq - (b*u1*w1 + c*(u2*w1+u1*w2)) * hD
  have h2 : (a*u1^2 + b*u1*u2 + c*u2^2) * w2^2 = 0 := by
    linear_combination u2^2 * hq + (a*(u1*w2+u2*w1) + b*u2*w2) * hD
  rcases hw with hw | hw
  · exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero 2 hw)
  · exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero 2 hw)

lemma cc_three {K : Type*} [Field K] (a b c u1 u2 v1 v2 w1 w2 : K) (hΔ : 4*a*c - b^2 ≠ 0)
    (hu : a*u1^2 + b*u1*u2 + c*u2^2 = 0) (hv : a*v1^2 + b*v1*v2 + c*v2^2 = 0)
    (hw : a*w1^2 + b*w1*w2 + c*w2^2 = 0)
    (huv : u1*v2 ≠ u2*v1) (hvw : w1*v2 ≠ w2*v1) (huw : u1*w2 ≠ u2*w1) : False := by
  have hβ : (w1*v2 - w2*v1) * (u1*w2 - u2*w1) * (2*a*u1*v1 + b*(u1*v2 + u2*v1) + 2*c*u2*v2) = 0 := by
    linear_combination (u1*v2-u2*v1)^2 * hw - (w1*v2-w2*v1)^2 * hu - (u1*w2-u2*w1)^2 * hv
  rcases mul_eq_zero.mp hβ with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact hvw (sub_eq_zero.mp h)
    · exact huw (sub_eq_zero.mp h)
  · exact huv (cc_par a b c u1 u2 v1 v2 hΔ hv h)

lemma par_scale {K : Type*} [Field K] (w1 w2 v1 v2 : K) (hw : w1 ≠ 0 ∨ w2 ≠ 0)
    (h : w1 * v2 = w2 * v1) : ∃ t, v1 = t * w1 ∧ v2 = t * w2 := by
  by_cases h1 : w1 = 0
  · have h2 : w2 ≠ 0 := hw.resolve_left (not_not.mpr h1)
    refine ⟨v2 / w2, ?_, by field_simp⟩
    subst h1
    have : v1 = 0 := by
      have := h.symm; simp at this; tauto
    rw [this]; ring
  · refine ⟨v1 / w1, by field_simp, ?_⟩
    field_simp; linear_combination h

lemma cc_line {K : Type*} [Field K] (a b c k m1 m2 x1 x2 y1 y2 z1 z2 : K) (hΔ : 4*a*c - b^2 ≠ 0)
    (hk : k ≠ 0)
    (hx : a*(x1-m1)^2 + b*(x1-m1)*(x2-m2) + c*(x2-m2)^2 = k)
    (hy : a*(y1-m1)^2 + b*(y1-m1)*(y2-m2) + c*(y2-m2)^2 = k)
    (hz : a*(z1-m1)^2 + b*(z1-m1)*(z2-m2) + c*(z2-m2)^2 = k)
    (hxy : (x1, x2) ≠ (y1, y2)) (hxz : (x1, x2) ≠ (z1, z2)) (hyz : (y1, y2) ≠ (z1, z2))
    (hpar : (y1-x1)*(z2-x2) = (y2-x2)*(z1-x1)) : False := by
  have hw : y1 - x1 ≠ 0 ∨ y2 - x2 ≠ 0 := by
    by_contra h; simp only [not_or, not_not, sub_eq_zero] at h; rw [h.1, h.2] at hxy; exact hxy rfl
  obtain ⟨t, ht1, ht2⟩ := par_scale _ _ _ _ hw hpar
  have hz1 : z1 = x1 + t*(y1-x1) := by linear_combination ht1
  have hz2 : z2 = x2 + t*(y2-x2) := by linear_combination ht2
  subst hz1 hz2
  have ht0 : t ≠ 0 := by rintro rfl; apply hxz; simp
  have ht1' : t - 1 ≠ 0 := by
    intro h; have : t = 1 := by linear_combination h
    subst this; apply hyz; simp
  have E1 : (2*a*(x1-m1)*(y1-x1) + b*((x1-m1)*(y2-x2) + (x2-m2)*(y1-x1)) + 2*c*(x2-m2)*(y2-x2))
      + (a*(y1-x1)^2 + b*(y1-x1)*(y2-x2) + c*(y2-x2)^2) = 0 := by linear_combination hy - hx
  have E2 : t * (2*a*(x1-m1)*(y1-x1) + b*((x1-m1)*(y2-x2) + (x2-m2)*(y1-x1)) + 2*c*(x2-m2)*(y2-x2))
      + t^2 * (a*(y1-x1)^2 + b*(y1-x1)*(y2-x2) + c*(y2-x2)^2) = 0 := by linear_combination hz - hx
  have E3 : (t * (t-1)) * (a*(y1-x1)^2 + b*(y1-x1)*(y2-x2) + c*(y2-x2)^2) = 0 := by
    linear_combination E2 - t * E1
  have hq := (mul_eq_zero.mp E3).resolve_left (mul_ne_zero ht0 ht1')
  have hβ : 2*a*(x1-m1)*(y1-x1) + b*((x1-m1)*(y2-x2) + (x2-m2)*(y1-x1)) + 2*c*(x2-m2)*(y2-x2) = 0 := by
    linear_combination E1 - hq
  have hD := cc_par a b c _ _ _ _ hΔ hq hβ
  have := cc_iso a b c _ _ _ _ hD hq hw
  exact hk (by rw [← hx, this])

lemma dir_eq_iff {K : Type*} [Field K] [DecidableEq K] (w1 w2 v1 v2 : K) (hw : w1 ≠ 0 ∨ w2 ≠ 0)
    (hv : v1 ≠ 0 ∨ v2 ≠ 0) :
    ((if w1 = 0 then none else some (w2/w1)) = (if v1 = 0 then none else some (v2/v1)) : Prop) ↔
      w1 * v2 = w2 * v1 := by
  by_cases h1 : w1 = 0 <;> by_cases h2 : v1 = 0 <;> simp only [h1, h2, if_true, if_false]
  · simp
  · simp only [reduceCtorEq, false_iff, zero_mul]
    have := hw.resolve_left (not_not.mpr h1)
    exact fun h => (mul_ne_zero this h2) h.symm
  · simp only [reduceCtorEq, false_iff, mul_zero]
    have := hv.resolve_left (not_not.mpr h2)
    exact fun h => (mul_ne_zero h1 this) h
  · rw [Option.some.injEq, div_eq_div_iff h1 h2]; constructor <;> intro h <;> linear_combination -h


lemma central_case (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (S : Finset (GroupPoints p)) (hS : S.card = p)
    (hSid : IsSidon S)
    (hnc : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
      (x.1 - z.1) * (y.2 - z.2) ≠ (y.1 - z.1) * (x.2 - z.2))
    (a b c d e f : ZMod p) (hdisc : b ^ 2 ≠ 4 * a * c)
    (hQ : ∀ s ∈ S, a * s.1 ^ 2 + b * s.1 * s.2 + c * s.2 ^ 2 + d * s.1 + e * s.2 + f = 0) :
    False := by
  have : Fact p.Prime := ⟨hp⟩
  have hΔ : 4*a*c - b^2 ≠ 0 := fun h => hdisc (by linear_combination -h)
  obtain ⟨m1, m2, hm1, hm2⟩ : ∃ m1 m2 : ZMod p, 2*a*m1 + b*m2 + d = 0 ∧ b*m1 + 2*c*m2 + e = 0 :=
    ⟨(b*e - 2*c*d)/(4*a*c - b^2), (b*d - 2*a*e)/(4*a*c - b^2),
      by linear_combination (-d) * mul_inv_cancel₀ hΔ, by linear_combination (-e) * mul_inv_cancel₀ hΔ⟩
  obtain ⟨κ, hC⟩ : ∃ κ : ZMod p, ∀ s ∈ S,
      a*(s.1-m1)^2 + b*(s.1-m1)*(s.2-m2) + c*(s.2-m2)^2 = -κ :=
    ⟨a*m1^2 + b*m1*m2 + c*m2^2 + d*m1 + e*m2 + f, fun s hs => by
      linear_combination hQ s hs - (s.1 - m1) * hm1 - (s.2 - m2) * hm2⟩
  by_cases hκ0 : κ = 0
  · subst hκ0
    have nz : ∀ R : GroupPoints p, R ≠ (m1, m2) → R.1 - m1 ≠ 0 ∨ R.2 - m2 ≠ 0 := by
      intro R hR; by_contra h; simp only [not_or, not_not, sub_eq_zero] at h
      exact hR (Prod.ext h.1 h.2)
    have hq0 : ∀ s ∈ S.erase (m1, m2), a*(s.1-m1)^2 + b*(s.1-m1)*(s.2-m2) + c*(s.2-m2)^2 = 0 :=
      fun s hs => by rw [hC s (Finset.mem_of_mem_erase hs), neg_zero]
    let dir : GroupPoints p → Option (ZMod p) := fun P =>
      if P.1 - m1 = 0 then none else some ((P.2 - m2)/(P.1 - m1))
    have hpar : ∀ x ∈ S.erase (m1, m2), ∀ y ∈ S.erase (m1, m2),
        (dir x = dir y ↔ (x.1-m1)*(y.2-m2) = (x.2-m2)*(y.1-m1)) := fun x hx y hy =>
      dir_eq_iff _ _ _ _ (nz x (Finset.ne_of_mem_erase hx)) (nz y (Finset.ne_of_mem_erase hy))
    have hI : ((S.erase (m1, m2)).image dir).card ≤ 2 := by
      by_contra h
      obtain ⟨d1, hd1, d2, hd2, d3, hd3, h12, h13, h23⟩ :=
        (Finset.two_lt_card (s := (S.erase (m1, m2)).image dir)).mp (by omega)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd1
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd2
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hd3
      exact cc_three a b c (x.1-m1) (x.2-m2) (y.1-m1) (y.2-m2) (z.1-m1) (z.2-m2) hΔ
        (hq0 x hx) (hq0 y hy) (hq0 z hz) (fun h => h12 ((hpar x hx y hy).mpr h))
        (fun h => h23 ((hpar z hz y hy).mpr h).symm) (fun h => h13 ((hpar x hx z hz).mpr h))
    by_cases hmS : (m1, m2) ∈ S
    · have hfib : ∀ d ∈ (S.erase (m1, m2)).image dir,
          ((S.erase (m1, m2)).filter (fun s => dir s = d)).card ≤ 1 := by
        intro d _
        rw [Finset.card_le_one]
        intro x hx y hy
        by_contra hne
        rw [Finset.mem_filter] at hx hy
        have := (hpar x hx.1 y hy.1).mp (hx.2.trans hy.2.symm)
        exact hnc x (Finset.mem_of_mem_erase hx.1) y (Finset.mem_of_mem_erase hy.1) (m1, m2) hmS
          hne (Finset.ne_of_mem_erase hx.1) (Finset.ne_of_mem_erase hy.1)
          (by dsimp only; linear_combination this)
      have := Finset.card_le_mul_card_image _ 1 hfib
      rw [Finset.card_erase_of_mem hmS, hS] at this
      omega
    · have hfib : ∀ d ∈ (S.erase (m1, m2)).image dir,
          ((S.erase (m1, m2)).filter (fun s => dir s = d)).card ≤ 2 := by
        intro d _
        by_contra h
        obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ :=
          (Finset.two_lt_card (s := (S.erase (m1, m2)).filter (fun s => dir s = d))).mp (by omega)
        rw [Finset.mem_filter] at hx hy hz
        have P1 := (hpar x hx.1 y hy.1).mp (hx.2.trans hy.2.symm)
        have P2 := (hpar x hx.1 z hz.1).mp (hx.2.trans hz.2.symm)
        have P3 := (hpar y hy.1 z hz.1).mp (hy.2.trans hz.2.symm)
        exact hnc x (Finset.mem_of_mem_erase hx.1) y (Finset.mem_of_mem_erase hy.1) z
          (Finset.mem_of_mem_erase hz.1) hxy hxz hyz (by linear_combination P1 - P2 + P3)
      have := Finset.card_le_mul_card_image _ 2 hfib
      have hc : (S.erase (m1, m2)).card = p := by rw [Finset.erase_eq_of_notMem hmS, hS]
      omega
  · let σ : GroupPoints p → GroupPoints p := fun P => (2*m1 - P.1, 2*m2 - P.2)
    have hσσ : ∀ P, σ (σ P) = P := by intro P; simp only [σ]; ext <;> ring
    have hσinj : Function.Injective σ := fun P R h => by rw [← hσσ P, h, hσσ]
    have hTC : ∀ P ∈ S ∪ S.image σ,
        a*(P.1-m1)^2 + b*(P.1-m1)*(P.2-m2) + c*(P.2-m2)^2 = -κ := by
      intro P hP
      rcases Finset.mem_union.mp hP with h | h
      · exact hC P h
      · obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp h
        simp only [σ]; linear_combination hC R hR
    have hinter : (S ∩ S.image σ).card ≤ 2 := by
      rcases (S ∩ S.image σ).eq_empty_or_nonempty with h | ⟨P, hP⟩
      · simp [h]
      have key : ∀ R ∈ S ∩ S.image σ, R ∈ S ∧ σ R ∈ S := by
        intro R hR
        obtain ⟨hR1, hR2⟩ := Finset.mem_inter.mp hR
        obtain ⟨R', hR', rfl⟩ := Finset.mem_image.mp hR2
        exact ⟨hR1, by rw [hσσ]; exact hR'⟩
      obtain ⟨hP1, hP2⟩ := key P hP
      refine (Finset.card_le_card (t := {P, σ P}) ?_).trans Finset.card_le_two
      intro R hR
      obtain ⟨hR1, hR2⟩ := key R hR
      have hsum : P + σ P = R + σ R := by
        simp only [σ]; ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
      rcases hSid P hP1 (σ P) hP2 R hR1 (σ R) hR2 hsum with h | h
      · simp [h.1]
      · simp [h.2]
    have hσS : (S.image σ).card = p := by rw [Finset.card_image_of_injective _ hσinj, hS]
    have hTlow := Finset.card_union_add_card_inter S (S.image σ)
    obtain ⟨P0, hP0⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    have hP0T : P0 ∈ S ∪ S.image σ := Finset.mem_union_left _ hP0
    let dir : GroupPoints p → Option (ZMod p) := fun P =>
      if P.1 - P0.1 = 0 then none else some ((P.2 - P0.2)/(P.1 - P0.1))
    have nz : ∀ R : GroupPoints p, R ≠ P0 → R.1 - P0.1 ≠ 0 ∨ R.2 - P0.2 ≠ 0 := by
      intro R hR; by_contra h; simp only [not_or, not_not, sub_eq_zero] at h
      exact hR (Prod.ext h.1 h.2)
    have hinj : Set.InjOn dir ((S ∪ S.image σ).erase P0) := by
      intro P hP P' hP' hPP'
      by_contra hne
      have hP := Finset.mem_erase.mp hP
      have hP' := Finset.mem_erase.mp hP'
      have hpar := (dir_eq_iff _ _ _ _ (nz P hP.1) (nz P' hP'.1)).mp hPP'
      exact cc_line a b c (-κ) m1 m2 P0.1 P0.2 P.1 P.2 P'.1 P'.2 hΔ (neg_ne_zero.mpr hκ0)
        (hTC P0 hP0T) (hTC P hP.2) (hTC P' hP'.2) (Ne.symm hP.1) (Ne.symm hP'.1) hne hpar
    have hup := Finset.card_le_card_of_injOn dir (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    rw [Finset.card_univ, Fintype.card_option, ZMod.card, Finset.card_erase_of_mem hP0T] at hup
    omega


lemma pb_inj2 {K : Type*} [Field K] (α β d e x1 x2 y1 y2 : K) (hΔ : α * e - β * d ≠ 0)
    (h1 : α * x1 + β * x2 = α * y1 + β * y2) (h2 : d * x1 + e * x2 = d * y1 + e * y2) :
    x1 = y1 ∧ x2 = y2 := by
  constructor
  · have : (α * e - β * d) * (x1 - y1) = 0 := by linear_combination e * h1 - β * h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hΔ)
  · have : (α * e - β * d) * (x2 - y2) = 0 := by linear_combination α * h2 - d * h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hΔ)

lemma pb_fib2 {K : Type*} [Field K] (δ h1 h2 : K) (h1z : h1 ≠ 0) (h2z : h2 ≠ 0) (h12 : h1 ≠ h2)
    (e : δ / h1 + h1 = δ / h2 + h2) : h1 * h2 = δ := by
  have : (h1 - h2) * (h1 * h2 - δ) = 0 := by
    field_simp at e
    linear_combination e
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h12))

lemma par_core_big (p : ℕ) (hp : p.Prime) (h13 : 13 ≤ p) (S A : Finset (GroupPoints p))
    (hS : S.card = p) (hSid : IsSidon S) (hAS : A ⊆ S)
    (hk4' : 4 * (p - A.card) + 3 < p)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
      (x.1 - z.1) * (y.2 - z.2) ≠ (y.1 - z.1) * (x.2 - z.2))
    (α β μ d e f : ZMod p) (hαβ : ¬ (α = 0 ∧ β = 0)) (hμ : μ ≠ 0)
    (hQ : ∀ s ∈ A, μ * (α * s.1 + β * s.2) ^ 2 + d * s.1 + e * s.2 + f = 0) :
    (∀ s ∈ S, μ * (α * s.1 + β * s.2) ^ 2 + d * s.1 + e * s.2 + f = 0) ∧
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
      (x.1 - z.1) * (y.2 - z.2) ≠ (y.1 - z.1) * (x.2 - z.2)) := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  have hAp : A.card ≤ p := by have := Finset.card_le_card hAS; omega
  obtain ⟨k, hkp⟩ : ∃ k, p = A.card + k := ⟨p - A.card, by omega⟩
  have hk4 : 4 * k + 3 < p := by omega
  have h4 : (4 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((4 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 4 p).mp h')
    omega
  have h2 : (2 : ZMod p) ≠ 0 := fun h => h4 (by linear_combination 2 * h)
  let L : GroupPoints p → ZMod p := fun s => α * s.1 + β * s.2
  let M : GroupPoints p → ZMod p := fun s => d * s.1 + e * s.2
  have hQLM : ∀ s : GroupPoints p,
      μ * (α * s.1 + β * s.2) ^ 2 + d * s.1 + e * s.2 + f = μ * L s ^ 2 + M s + f :=
    fun s => by simp only [L, M]; ring
  by_cases hΔ : α * e - β * d = 0
  · exfalso
    have hD : d * β - e * α = 0 := by linear_combination -hΔ
    obtain ⟨l, hdl, hel⟩ : ∃ l : ZMod p, d = l * α ∧ e = l * β := by
      by_cases hα : α = 0
      · have hβ : β ≠ 0 := fun h => hαβ ⟨hα, h⟩
        refine ⟨e / β, ?_, (div_mul_cancel₀ e hβ).symm⟩
        subst hα
        have : d * β = 0 := by linear_combination hD
        rcases mul_eq_zero.mp this with h | h
        · simp [h]
        · exact absurd h hβ
      · refine ⟨d / α, (div_mul_cancel₀ d hα).symm, ?_⟩
        rw [div_mul_eq_mul_div, eq_div_iff hα]
        linear_combination -hD
    have hroot : ∀ s ∈ A, μ * L s ^ 2 + l * L s + f = 0 := by
      intro s hs
      have := hQ s hs
      rw [hdl, hel] at this
      simp only [L]
      linear_combination this
    have hT : (A.image L).card ≤ 2 := by
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨t1, t2, t3, h1, h2, h3, h12, h13, h23⟩ := Finset.two_lt_card_iff.mp hlt
      simp only [Finset.mem_image] at h1 h2 h3
      obtain ⟨s1, hs1, rfl⟩ := h1
      obtain ⟨s2, hs2, rfl⟩ := h2
      obtain ⟨s3, hs3, rfl⟩ := h3
      have r1 := hroot s1 hs1
      have r2 := hroot s2 hs2
      have r3 := hroot s3 hs3
      have e12 : μ * (L s1 + L s2) + l = 0 :=
        mul_left_cancel₀ (sub_ne_zero.mpr h12) (by linear_combination r1 - r2)
      have e13 : μ * (L s1 + L s3) + l = 0 :=
        mul_left_cancel₀ (sub_ne_zero.mpr h13) (by linear_combination r1 - r3)
      have e23 : μ * (L s2 - L s3) = 0 := by linear_combination e12 - e13
      rcases mul_eq_zero.mp e23 with h | h
      · exact hμ h
      · exact h23 (sub_eq_zero.mp h)
    obtain ⟨t0, -, ht0⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := A)
      (t := A.image L) (f := L) (n := 2) (fun s hs => Finset.mem_image_of_mem L hs)
      (by omega)
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp ht0
    rw [Finset.mem_filter] at hx hy hz
    apply hA x hx.1 y hy.1 z hz.1 hxy hxz hyz
    have hxz' : α * (x.1 - z.1) + β * (x.2 - z.2) = 0 := by
      have := hx.2.trans hz.2.symm
      simp only [L] at this
      linear_combination this
    have hyz' : α * (y.1 - z.1) + β * (y.2 - z.2) = 0 := by
      have := hy.2.trans hz.2.symm
      simp only [L] at this
      linear_combination this
    by_cases hβ : β = 0
    · have hα : α ≠ 0 := fun h => hαβ ⟨h, hβ⟩
      apply mul_left_cancel₀ hα
      linear_combination (y.2 - z.2) * hxz' - (x.2 - z.2) * hyz'
    · apply mul_left_cancel₀ hβ
      linear_combination (x.1 - z.1) * hyz' - (y.1 - z.1) * hxz'
  have hinj : ∀ x y : GroupPoints p, L x = L y → M x = M y → x = y := fun x y h1 h2 => by
    obtain ⟨e1, e2⟩ := pb_inj2 α β d e x.1 x.2 y.1 y.2 hΔ h1 h2
    exact Prod.ext e1 e2
  obtain ⟨pt, hptL, hptM⟩ : ∃ pt : ZMod p → GroupPoints p,
      (∀ u, L (pt u) = u) ∧ (∀ u, M (pt u) = -μ * u ^ 2 - f) :=
    ⟨fun u => ((e * u - β * (-μ * u ^ 2 - f)) * (α * e - β * d)⁻¹,
        (α * (-μ * u ^ 2 - f) - d * u) * (α * e - β * d)⁻¹),
      fun u => by simp only [L]; linear_combination u * mul_inv_cancel₀ hΔ,
      fun u => by simp only [M]; linear_combination (-μ * u ^ 2 - f) * mul_inv_cancel₀ hΔ⟩
  have hon : ∀ s, μ * L s ^ 2 + M s + f = 0 → s = pt (L s) := fun s hs =>
    hinj _ _ (hptL _).symm (by rw [hptM]; linear_combination hs)
  have hptQ : ∀ u, μ * L (pt u) ^ 2 + M (pt u) + f = 0 := fun u => by rw [hptL, hptM]; ring
  have hLadd : ∀ x y : GroupPoints p, L (x + y) = L x + L y := fun x y => by
    simp only [L, Prod.fst_add, Prod.snd_add]; ring
  have hMadd : ∀ x y : GroupPoints p, M (x + y) = M x + M y := fun x y => by
    simp only [M, Prod.fst_add, Prod.snd_add]; ring
  obtain ⟨E, hEc, hE⟩ : ∃ E : Finset (ZMod p), E.card = k ∧ ∀ u, u ∉ E → pt u ∈ A := by
    have hAon : ∀ s ∈ A, μ * L s ^ 2 + M s + f = 0 := fun s hs => by rw [← hQLM]; exact hQ s hs
    refine ⟨Finset.univ \ A.image L, ?_, ?_⟩
    · rw [Finset.card_univ_sdiff, ZMod.card, Finset.card_image_of_injOn]
      · omega
      · intro x hx y hy hxy
        calc x = pt (L x) := hon x (hAon x hx)
          _ = pt (L y) := by rw [hxy]
          _ = y := (hon y (hAon y hy)).symm
    · intro u hu
      have : u ∈ A.image L := by simpa using hu
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp this
      rw [← hon s (hAon s hs)]; exact hs
  have hall : ∀ s ∈ S, μ * L s ^ 2 + M s + f = 0 := by
    intro q hq
    by_contra hδ
    obtain ⟨u0, hu0⟩ : ∃ u0, L q = u0 := ⟨_, rfl⟩
    obtain ⟨δ, hδdef⟩ : ∃ δ, δ = μ * u0 ^ 2 + M q + f := ⟨_, rfl⟩
    have hδ0 : δ ≠ 0 := by rw [hδdef, ← hu0]; exact hδ
    obtain ⟨δ', hδ'def⟩ : ∃ δ', 2 * μ * δ' = δ :=
      ⟨δ / (2 * μ), mul_div_cancel₀ _ (mul_ne_zero h2 hμ)⟩
    have hδ' : δ' ≠ 0 := by rintro rfl; apply hδ0; rw [← hδ'def]; ring
    have good : ∀ h : ZMod p, h ≠ 0 →
        u0 - h ∈ E ∨ u0 - δ' / h ∈ E ∨ u0 - δ' / h - h ∈ E := by
      intro h hh
      by_contra hc
      simp only [not_or] at hc
      obtain ⟨c3, c1, c2⟩ := hc
      have hU := hE _ c1
      have hW := hE _ c3
      have hV := hE _ c2
      have hsum : pt (u0 - δ' / h) + pt (u0 - h) = pt (u0 - δ' / h - h) + q := by
        apply hinj
        · rw [hLadd, hLadd, hptL, hptL, hptL, hu0]; ring
        · rw [hMadd, hMadd, hptM, hptM, hptM]
          have e1 : δ' / h * h = δ' := div_mul_cancel₀ _ hh
          linear_combination 2 * μ * e1 + hδ'def + hδdef
      rcases hSid _ (hAS hU) _ (hAS hW) _ (hAS hV) _ hq hsum with ⟨h1, -⟩ | ⟨h1, -⟩
      · have := congrArg L h1
        rw [hptL, hptL] at this
        exact hh (by linear_combination this)
      · apply hδ; rw [← h1]; exact hptQ _
    let Z := (Finset.univ : Finset (ZMod p)).erase 0
    have hZ : Z.card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    have hsub : Z ⊆ Z.filter (fun h => u0 - h ∈ E) ∪ Z.filter (fun h => u0 - δ' / h ∈ E) ∪
        Z.filter (fun h => u0 - δ' / h - h ∈ E) := by
      intro h hh
      have hh0 : h ≠ 0 := Finset.ne_of_mem_erase hh
      simp only [Finset.mem_union, Finset.mem_filter]
      rcases good h hh0 with g | g | g <;> simp [hh, g]
    have c1 : (Z.filter (fun h => u0 - h ∈ E)).card ≤ E.card :=
      Finset.card_le_card_of_injOn (fun h => u0 - h)
        (fun h hh => Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hh)).2)
        (fun x _ y _ hxy => by simp only at hxy; linear_combination -hxy)
    have c2 : (Z.filter (fun h => u0 - δ' / h ∈ E)).card ≤ E.card :=
      Finset.card_le_card_of_injOn (fun h => u0 - δ' / h)
        (fun h hh => Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hh)).2)
        (fun x hx y hy hxy => by
          have hx0 : x ≠ 0 :=
            Finset.ne_of_mem_erase (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
          have hy0 : y ≠ 0 :=
            Finset.ne_of_mem_erase (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1
          simp only at hxy
          have : δ' / x = δ' / y := by linear_combination -hxy
          rw [div_eq_div_iff hx0 hy0] at this
          exact (mul_left_cancel₀ hδ' this).symm)
    have c3 : (Z.filter (fun h => u0 - δ' / h - h ∈ E)).card ≤ 2 * E.card := by
      refine Finset.card_le_mul_card_image_of_maps_to (f := fun h => u0 - δ' / h - h)
        (fun h hh => (Finset.mem_filter.mp hh).2) 2 ?_
      intro t _
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hlt
      simp only [Finset.mem_filter] at hx hy hz
      have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx.1.1
      have hy0 : y ≠ 0 := Finset.ne_of_mem_erase hy.1.1
      have hz0 : z ≠ 0 := Finset.ne_of_mem_erase hz.1.1
      have exy := pb_fib2 δ' x y hx0 hy0 hxy (by linear_combination hy.2 - hx.2)
      have exz := pb_fib2 δ' x z hx0 hz0 hxz (by linear_combination hz.2 - hx.2)
      exact hyz (mul_left_cancel₀ hx0 (exy.trans exz.symm))
    have := Finset.card_le_card hsub
    have u1 := Finset.card_union_le (Z.filter (fun h => u0 - h ∈ E) ∪
      Z.filter (fun h => u0 - δ' / h ∈ E)) (Z.filter (fun h => u0 - δ' / h - h ∈ E))
    have u2 := Finset.card_union_le (Z.filter (fun h => u0 - h ∈ E))
      (Z.filter (fun h => u0 - δ' / h ∈ E))
    omega
  refine ⟨fun s hs => by rw [hQLM]; exact hall s hs, ?_⟩
  intro x hx y hy z hz hxy hxz hyz hcol
  have ex := hall x hx
  have ey := hall y hy
  have ez := hall z hz
  have hne : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → L s - L t ≠ 0 := by
    intro s hs t ht hst h
    apply hst
    calc s = pt (L s) := hon s (hall s hs)
      _ = pt (L t) := by rw [sub_eq_zero.mp h]
      _ = t := (hon t (hall t ht)).symm
  have hlin : (L x - L z) * (M y - M z) = (L y - L z) * (M x - M z) := by
    simp only [L, M]; linear_combination (α * e - β * d) * hcol
  have key : μ * ((L x - L z) * ((L y - L z) * (L y - L x))) = 0 := by
    linear_combination (-1) * hlin + (L x - L z) * (ey - ez) - (L y - L z) * (ex - ez)
  rcases mul_eq_zero.mp key with h | h
  · exact hμ h
  rcases mul_eq_zero.mp h with h | h
  · exact hne x hx z hz hxz h
  rcases mul_eq_zero.mp h with h | h
  · exact hne y hy z hz hyz h
  · exact hne y hy x hx (Ne.symm hxy) h

/-- An arc A of S on a parabolic conic, with |A| near p, forces S onto the conic, and S is then an arc. -/
lemma par_big (p : ℕ) (hp : p.Prime) (h13 : 13 ≤ p) (S A : Finset (GroupPoints p))
    (hS : S.card = p) (hSid : IsSidon S) (hAS : A ⊆ S)
    (hk4' : 4 * (p - A.card) + 3 < p)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
      (x.1 - z.1) * (y.2 - z.2) ≠ (y.1 - z.1) * (x.2 - z.2))
    (a b c d e f : ZMod p) (habc : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) (hdisc : b ^ 2 = 4 * a * c)
    (hQ : ∀ s ∈ A, a * s.1 ^ 2 + b * s.1 * s.2 + c * s.2 ^ 2 + d * s.1 + e * s.2 + f = 0) :
    (∀ s ∈ S, a * s.1 ^ 2 + b * s.1 * s.2 + c * s.2 ^ 2 + d * s.1 + e * s.2 + f = 0) ∧
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
      (x.1 - z.1) * (y.2 - z.2) ≠ (y.1 - z.1) * (x.2 - z.2)) := by
  have : Fact p.Prime := ⟨hp⟩
  have h4 : (4 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((4 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 4 p).mp h')
    omega
  have h2 : (2 : ZMod p) ≠ 0 := fun h => h4 (by linear_combination 2 * h)
  by_cases ha : a = 0
  · subst ha
    have hb : b = 0 := by
      have : b ^ 2 = 0 := by rw [hdisc]; ring
      simpa using this
    subst hb
    have hc : c ≠ 0 := fun h => habc ⟨rfl, rfl, h⟩
    obtain ⟨h1, h2⟩ := par_core_big p hp h13 S A hS hSid hAS hk4' hA 0 1 c d e f (by simp) hc
      (fun s hs => by have := hQ s hs; linear_combination this)
    exact ⟨fun s hs => by have := h1 s hs; linear_combination this, h2⟩
  · have h4a : (4 : ZMod p) * a ≠ 0 := mul_ne_zero h4 ha
    have key : ∀ s : GroupPoints p, (4 * a)⁻¹ * (2 * a * s.1 + b * s.2) ^ 2 =
        a * s.1 ^ 2 + b * s.1 * s.2 + c * s.2 ^ 2 := by
      intro s
      rw [inv_mul_eq_iff_eq_mul₀ h4a]
      linear_combination s.2 ^ 2 * hdisc
    obtain ⟨h1, h2⟩ := par_core_big p hp h13 S A hS hSid hAS hk4' hA (2 * a) b (4 * a)⁻¹ d e f
      (fun h => ha ((mul_eq_zero.mp h.1).resolve_left h2)) (inv_ne_zero h4a)
      (fun s hs => by rw [key]; exact hQ s hs)
    exact ⟨fun s hs => by have := h1 s hs; rw [key] at this; exact this, h2⟩

/-- An arc A of a Sidon set on a central conic, with |A| near p, is impossible. -/
lemma cen_big (p : ℕ) (hp : p.Prime) (h13 : 13 ≤ p) (S A : Finset (GroupPoints p))
    (hSid : IsSidon S) (hAS : A ⊆ S) (hAp : A.card ≤ p)
    (hbig : p + 6 ≤ 2 * A.card)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
      (x.1 - z.1) * (y.2 - z.2) ≠ (y.1 - z.1) * (x.2 - z.2))
    (a b c d e f : ZMod p) (hdisc : b ^ 2 ≠ 4 * a * c)
    (hQ : ∀ s ∈ A, a * s.1 ^ 2 + b * s.1 * s.2 + c * s.2 ^ 2 + d * s.1 + e * s.2 + f = 0) :
    False := by
  have : Fact p.Prime := ⟨hp⟩
  have hΔ : 4*a*c - b^2 ≠ 0 := fun h => hdisc (by linear_combination -h)
  obtain ⟨m1, m2, hm1, hm2⟩ : ∃ m1 m2 : ZMod p, 2*a*m1 + b*m2 + d = 0 ∧ b*m1 + 2*c*m2 + e = 0 :=
    ⟨(b*e - 2*c*d)/(4*a*c - b^2), (b*d - 2*a*e)/(4*a*c - b^2),
      by linear_combination (-d) * mul_inv_cancel₀ hΔ, by linear_combination (-e) * mul_inv_cancel₀ hΔ⟩
  obtain ⟨κ, hC⟩ : ∃ κ : ZMod p, ∀ s ∈ A,
      a*(s.1-m1)^2 + b*(s.1-m1)*(s.2-m2) + c*(s.2-m2)^2 = -κ :=
    ⟨a*m1^2 + b*m1*m2 + c*m2^2 + d*m1 + e*m2 + f, fun s hs => by
      linear_combination hQ s hs - (s.1 - m1) * hm1 - (s.2 - m2) * hm2⟩
  by_cases hκ0 : κ = 0
  · subst hκ0
    have nz : ∀ R : GroupPoints p, R ≠ (m1, m2) → R.1 - m1 ≠ 0 ∨ R.2 - m2 ≠ 0 := by
      intro R hR; by_contra h; simp only [not_or, not_not, sub_eq_zero] at h
      exact hR (Prod.ext h.1 h.2)
    have hq0 : ∀ s ∈ A.erase (m1, m2), a*(s.1-m1)^2 + b*(s.1-m1)*(s.2-m2) + c*(s.2-m2)^2 = 0 :=
      fun s hs => by rw [hC s (Finset.mem_of_mem_erase hs), neg_zero]
    let dir : GroupPoints p → Option (ZMod p) := fun P =>
      if P.1 - m1 = 0 then none else some ((P.2 - m2)/(P.1 - m1))
    have hpar : ∀ x ∈ A.erase (m1, m2), ∀ y ∈ A.erase (m1, m2),
        (dir x = dir y ↔ (x.1-m1)*(y.2-m2) = (x.2-m2)*(y.1-m1)) := fun x hx y hy =>
      dir_eq_iff _ _ _ _ (nz x (Finset.ne_of_mem_erase hx)) (nz y (Finset.ne_of_mem_erase hy))
    have hI : ((A.erase (m1, m2)).image dir).card ≤ 2 := by
      by_contra h
      obtain ⟨d1, hd1, d2, hd2, d3, hd3, h12, h13, h23⟩ :=
        (Finset.two_lt_card (s := (A.erase (m1, m2)).image dir)).mp (by omega)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd1
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd2
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hd3
      exact cc_three a b c (x.1-m1) (x.2-m2) (y.1-m1) (y.2-m2) (z.1-m1) (z.2-m2) hΔ
        (hq0 x hx) (hq0 y hy) (hq0 z hz) (fun h => h12 ((hpar x hx y hy).mpr h))
        (fun h => h23 ((hpar z hz y hy).mpr h).symm) (fun h => h13 ((hpar x hx z hz).mpr h))
    by_cases hmS : (m1, m2) ∈ A
    · have hfib : ∀ d ∈ (A.erase (m1, m2)).image dir,
          ((A.erase (m1, m2)).filter (fun s => dir s = d)).card ≤ 1 := by
        intro d _
        rw [Finset.card_le_one]
        intro x hx y hy
        by_contra hne
        rw [Finset.mem_filter] at hx hy
        have := (hpar x hx.1 y hy.1).mp (hx.2.trans hy.2.symm)
        exact hA x (Finset.mem_of_mem_erase hx.1) y (Finset.mem_of_mem_erase hy.1) (m1, m2) hmS
          hne (Finset.ne_of_mem_erase hx.1) (Finset.ne_of_mem_erase hy.1)
          (by dsimp only; linear_combination this)
      have := Finset.card_le_mul_card_image _ 1 hfib
      rw [Finset.card_erase_of_mem hmS] at this
      omega
    · have hfib : ∀ d ∈ (A.erase (m1, m2)).image dir,
          ((A.erase (m1, m2)).filter (fun s => dir s = d)).card ≤ 2 := by
        intro d _
        by_contra h
        obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ :=
          (Finset.two_lt_card (s := (A.erase (m1, m2)).filter (fun s => dir s = d))).mp (by omega)
        rw [Finset.mem_filter] at hx hy hz
        have P1 := (hpar x hx.1 y hy.1).mp (hx.2.trans hy.2.symm)
        have P2 := (hpar x hx.1 z hz.1).mp (hx.2.trans hz.2.symm)
        have P3 := (hpar y hy.1 z hz.1).mp (hy.2.trans hz.2.symm)
        exact hA x (Finset.mem_of_mem_erase hx.1) y (Finset.mem_of_mem_erase hy.1) z
          (Finset.mem_of_mem_erase hz.1) hxy hxz hyz (by linear_combination P1 - P2 + P3)
      have := Finset.card_le_mul_card_image _ 2 hfib
      have hc : (A.erase (m1, m2)).card = A.card := by rw [Finset.erase_eq_of_notMem hmS]
      omega
  · let σ : GroupPoints p → GroupPoints p := fun P => (2*m1 - P.1, 2*m2 - P.2)
    have hσσ : ∀ P, σ (σ P) = P := by intro P; simp only [σ]; ext <;> ring
    have hσinj : Function.Injective σ := fun P R h => by rw [← hσσ P, h, hσσ]
    have hTC : ∀ P ∈ A ∪ A.image σ,
        a*(P.1-m1)^2 + b*(P.1-m1)*(P.2-m2) + c*(P.2-m2)^2 = -κ := by
      intro P hP
      rcases Finset.mem_union.mp hP with h | h
      · exact hC P h
      · obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp h
        simp only [σ]; linear_combination hC R hR
    have hinter : (A ∩ A.image σ).card ≤ 2 := by
      rcases (A ∩ A.image σ).eq_empty_or_nonempty with h | ⟨P, hP⟩
      · simp [h]
      have key : ∀ R ∈ A ∩ A.image σ, R ∈ S ∧ σ R ∈ S := by
        intro R hR
        obtain ⟨hR1, hR2⟩ := Finset.mem_inter.mp hR
        obtain ⟨R', hR', rfl⟩ := Finset.mem_image.mp hR2
        exact ⟨hAS hR1, hAS (by rw [hσσ]; exact hR')⟩
      obtain ⟨hP1, hP2⟩ := key P hP
      refine (Finset.card_le_card (t := {P, σ P}) ?_).trans Finset.card_le_two
      intro R hR
      obtain ⟨hR1, hR2⟩ := key R hR
      have hsum : P + σ P = R + σ R := by
        simp only [σ]; ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
      rcases hSid P hP1 (σ P) hP2 R hR1 (σ R) hR2 hsum with h | h
      · simp [h.1]
      · simp [h.2]
    have hσS : (A.image σ).card = A.card := Finset.card_image_of_injective _ hσinj
    have hTlow := Finset.card_union_add_card_inter A (A.image σ)
    obtain ⟨P0, hP0⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
    have hP0T : P0 ∈ A ∪ A.image σ := Finset.mem_union_left _ hP0
    let dir : GroupPoints p → Option (ZMod p) := fun P =>
      if P.1 - P0.1 = 0 then none else some ((P.2 - P0.2)/(P.1 - P0.1))
    have nz : ∀ R : GroupPoints p, R ≠ P0 → R.1 - P0.1 ≠ 0 ∨ R.2 - P0.2 ≠ 0 := by
      intro R hR; by_contra h; simp only [not_or, not_not, sub_eq_zero] at h
      exact hR (Prod.ext h.1 h.2)
    have hinj : Set.InjOn dir ((A ∪ A.image σ).erase P0) := by
      intro P hP P' hP' hPP'
      by_contra hne
      have hP := Finset.mem_erase.mp hP
      have hP' := Finset.mem_erase.mp hP'
      have hpar := (dir_eq_iff _ _ _ _ (nz P hP.1) (nz P' hP'.1)).mp hPP'
      exact cc_line a b c (-κ) m1 m2 P0.1 P0.2 P.1 P.2 P'.1 P'.2 hΔ (neg_ne_zero.mpr hκ0)
        (hTC P0 hP0T) (hTC P hP.2) (hTC P' hP'.2) (Ne.symm hP.1) (Ne.symm hP'.1) hne hpar
    have hup := Finset.card_le_card_of_injOn dir (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    rw [Finset.card_univ, Fintype.card_option, ZMod.card, Finset.card_erase_of_mem hP0T] at hup
    omega

/-- An arc with at least three points lies on no line. -/
lemma linear_arc (p : ℕ) (hp : p.Prime) (A : Finset (GroupPoints p)) (h3 : 2 < A.card)
    (hnc : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
      (x.1 - z.1) * (y.2 - z.2) ≠ (y.1 - z.1) * (x.2 - z.2))
    (d e f : ZMod p) (hne : ¬ (d = 0 ∧ e = 0 ∧ f = 0))
    (hQ : ∀ s ∈ A, d * s.1 + e * s.2 + f = 0) : False := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp h3
  have ex := hQ x hx
  have ey := hQ y hy
  have ez := hQ z hz
  have hA : d * (x.1 - z.1) + e * (x.2 - z.2) = 0 := by linear_combination ex - ez
  have hB : d * (y.1 - z.1) + e * (y.2 - z.2) = 0 := by linear_combination ey - ez
  apply hnc x hx y hy z hz hxy hxz hyz
  have hde : d ≠ 0 ∨ e ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨rfl, rfl⟩ := h
    exact hne ⟨rfl, rfl, by simpa using ex⟩
  rcases hde with hd | he
  · apply mul_left_cancel₀ hd
    linear_combination (y.2 - z.2) * hA - (x.2 - z.2) * hB
  · apply mul_left_cancel₀ he
    linear_combination (x.1 - z.1) * hB - (y.1 - z.1) * hA

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2107_05744.main := by
  intro h1 h2 h3 h4 p hp S hS hSid
  by_cases hp2 : p = 2
  · subst hp2; exact absurd hSid (two_vacuous S hS)
  by_cases hp3 : p = 3
  · subst hp3
    obtain ⟨v, hv, hfree⟩ := three_free S hS hSid
    exact of_free 3 hp S hS hSid v hv hfree
  have h5 : 5 ≤ p := by
    have h2le := hp.two_le
    have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
    omega
  obtain ⟨A, hAS, hAc, hA⟩ := h3 p hp S hS hSid
  rcases hAc with rfl | hbd
  · have hnc := hA
    obtain ⟨a, b, c, d, e, f, hne, hQ⟩ := h1 p hp hp2 A hS hnc
    by_cases habc : a = 0 ∧ b = 0 ∧ c = 0
    · obtain ⟨rfl, rfl, rfl⟩ := habc
      exact (linear_case p hp h5 A hS hnc d e f (by tauto) (fun s hs => by
        have := hQ s hs; simpa using this)).elim
    by_cases hdisc : b ^ 2 = 4 * a * c
    · obtain ⟨v, hv, hfree⟩ := parabolic_case p hp h5 A hS hnc a b c d e f habc hdisc hQ
      exact of_free p hp A hS hSid v hv hfree
    · exact (central_case p hp h5 A hS hSid hnc a b c d e f hdisc hQ).elim
  · have hAp : A.card ≤ p := by have := Finset.card_le_card hAS; omega
    have hfacts : 13 ≤ p ∧ 4 * (p - A.card) + 3 < p ∧ 5 ≤ A.card ∧ p + 6 ≤ 2 * A.card ∧
        2 < A.card := by
      rcases hbd with hbd | hbd
      · obtain ⟨k, hkp⟩ : ∃ k, p = A.card + k := ⟨p - A.card, by omega⟩
        have hbd' : (2 * k + 7) ^ 2 ≤ 4 * p := by
          have : 2 * p + 7 - 2 * A.card = 2 * k + 7 := by omega
          rw [this] at hbd; exact hbd
        have h49 : 49 ≤ 4 * p := le_trans (by nlinarith) hbd'
        have hk4 : 4 * k + 3 < p := by nlinarith
        have hA5 : 5 ≤ A.card := by nlinarith
        refine ⟨by omega, by omega, hA5, by omega, by omega⟩
      · refine ⟨by omega, by omega, by omega, by omega, by omega⟩
    obtain ⟨h13, hk4', hA5, hbig, h3A⟩ := hfacts
    obtain ⟨a, b, c, d, e, f, hne, hQ⟩ : ∃ a b c d e f : ZMod p,
        ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0) ∧
        ∀ s ∈ A, a * s.1 ^ 2 + b * s.1 * s.2 + c * s.2 ^ 2 + d * s.1 + e * s.2 + f = 0 := by
      rcases hbd with hbd | hbd
      · exact h2 p hp h13 A hAp hbd hA
      · exact h4 p hp A hbd hA
    by_cases habc : a = 0 ∧ b = 0 ∧ c = 0
    · obtain ⟨rfl, rfl, rfl⟩ := habc
      exact (linear_arc p hp A h3A hA d e f (by tauto) (fun s hs => by
        have := hQ s hs; simpa using this)).elim
    by_cases hdisc : b ^ 2 = 4 * a * c
    · obtain ⟨hQS, hnc⟩ := par_big p hp h13 S A hS hSid hAS hk4' hA a b c d e f habc hdisc hQ
      obtain ⟨v, hv, hfree⟩ := parabolic_case p hp h5 S hS hnc a b c d e f habc hdisc hQS
      exact of_free p hp S hS hSid v hv hfree
    · exact (cen_big p hp h13 S A hSid hAS hAp hbig hA a b c d e f hdisc hQ).elim

end OMA.R_arxiv_2107_05744_R2
