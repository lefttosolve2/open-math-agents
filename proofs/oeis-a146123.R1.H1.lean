import OMAReductions.R_oeis_a146123_R1

-- Proof of oeis-a146123.R1.H1
-- Credit: @tarnhold

/-!
For `n ≥ 12`, every admissible separated cluster family `F` has `1 ≤ |F| ≤ 8` clusters of size
`2 ≤ |c| ≤ 4` and coordinate span at most `4`. Classifying each cluster by its normalized shape
and boundary/interior zone mode partitions all valid clusters into finitely many classes whose
window weights are independent of `n` and satisfy `4 * dof ≤ cornerWeight`. Expanding pairwise
separation by inclusion-exclusion over conflict graphs `G` on `Fin k` kills all non-matching
or non-domino conflict graphs (since any two near clusters with combined window weights `≤ 4`
must both be dominoes, and no three can form a chain). Each surviving matching term factors into
isolated clusters and colliding domino pairs, giving a rational polynomial in `n` of degree at
most `4` for all `n ≥ 12`.
-/

open OMA.S_oeis_a146123

namespace OeisA146123H1Proof
open Classical

/-! ### Part 1: Polynomials of bounded degree for `n ≥ 12` -/

private def IsPolyLe (d : ℕ) (f : ℕ → ℚ) : Prop :=
  ∃ p : Polynomial ℚ, p.natDegree ≤ d ∧ ∀ n : ℕ, 12 ≤ n → f n = p.eval (n : ℚ)

private lemma isPolyLe_mono {d₁ d₂ : ℕ} {f : ℕ → ℚ} (hd : d₁ ≤ d₂) (hf : IsPolyLe d₁ f) :
    IsPolyLe d₂ f := by
  obtain ⟨p, hp, hev⟩ := hf
  exact ⟨p, hp.trans hd, hev⟩

private lemma isPolyLe_congr {d : ℕ} {f g : ℕ → ℚ} (h : ∀ n, 12 ≤ n → f n = g n)
    (hf : IsPolyLe d f) : IsPolyLe d g := by
  obtain ⟨p, hp, hev⟩ := hf
  exact ⟨p, hp, fun n hn => (h n hn).symm.trans (hev n hn)⟩

private lemma isPolyLe_const (c : ℚ) : IsPolyLe 0 (fun _ => c) := by
  refine ⟨Polynomial.C c, by simp, fun n _ => by simp⟩

private lemma isPolyLe_linear (a b : ℚ) : IsPolyLe 1 (fun n => a * (n : ℚ) + b) := by
  refine ⟨Polynomial.C a * Polynomial.X + Polynomial.C b, ?_, fun n _ => by simp⟩
  have h1 : (Polynomial.C a * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_le)
  have h2 : (Polynomial.C b).natDegree ≤ 1 := by rw [Polynomial.natDegree_C]; decide
  exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)

private lemma isPolyLe_smul {d : ℕ} {f : ℕ → ℚ} (c : ℚ) (hf : IsPolyLe d f) :
    IsPolyLe d (fun n => c * f n) := by
  obtain ⟨p, hp, hev⟩ := hf
  refine ⟨Polynomial.C c * p, ?_, fun n hn => by simp [hev n hn]⟩
  calc
    (Polynomial.C c * p).natDegree ≤ (Polynomial.C c).natDegree + p.natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ d := by simpa using hp

private lemma isPolyLe_add {d : ℕ} {f g : ℕ → ℚ} (hf : IsPolyLe d f) (hg : IsPolyLe d g) :
    IsPolyLe d (fun n => f n + g n) := by
  obtain ⟨p, hp, hevp⟩ := hf
  obtain ⟨q, hq, hevq⟩ := hg
  refine ⟨p + q, (Polynomial.natDegree_add_le p q).trans (max_le hp hq), fun n hn => ?_⟩
  simp [hevp n hn, hevq n hn]

private lemma isPolyLe_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (d : ℕ)
    (f : ι → ℕ → ℚ) (hf : ∀ i ∈ s, IsPolyLe d (f i)) :
    IsPolyLe d (fun n => ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using isPolyLe_mono (Nat.zero_le d) (isPolyLe_const 0)
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine isPolyLe_congr (fun n _ => by rw [Finset.sum_insert ha]) (isPolyLe_add h1 h2)

private lemma isPolyLe_mul {d₁ d₂ : ℕ} {f g : ℕ → ℚ} (hf : IsPolyLe d₁ f) (hg : IsPolyLe d₂ g) :
    IsPolyLe (d₁ + d₂) (fun n => f n * g n) := by
  obtain ⟨p, hp, hevp⟩ := hf
  obtain ⟨q, hq, hevq⟩ := hg
  refine ⟨p * q, (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hp hq), fun n hn => ?_⟩
  simp [hevp n hn, hevq n hn]

private lemma isPolyLe_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (d : ι → ℕ)
    (f : ι → ℕ → ℚ) (hf : ∀ i ∈ s, IsPolyLe (d i) (f i)) :
    IsPolyLe (∑ i ∈ s, d i) (fun n => ∏ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using isPolyLe_const 1
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha]
    refine isPolyLe_congr (fun n _ => by rw [Finset.prod_insert ha]) (isPolyLe_mul h1 h2)

private lemma exists_quartic_of_isPolyLe_four {f : ℕ → ℚ} (hf : IsPolyLe 4 f) :
    ∃ c₄ c₃ c₂ c₁ c₀ : ℚ, ∀ n : ℕ, 12 ≤ n →
      f n = c₄ * n ^ 4 + c₃ * n ^ 3 + c₂ * n ^ 2 + c₁ * n + c₀ := by
  obtain ⟨p, hp, hev⟩ := hf
  refine ⟨p.coeff 4, p.coeff 3, p.coeff 2, p.coeff 1, p.coeff 0, fun n hn => ?_⟩
  rw [hev n hn, Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hp (by decide : 4 < 5))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
  ring

/-! ### Part 2: Geometry of `Adj`, `NearP`, `ConnectedP`, `GoodP`, and Window Collapse -/

private abbrev Pt (n : ℕ) := Fin n × Fin n

private def NearP {n : ℕ} (p q : Pt n) : Prop :=
  p = q ∨ Adj p q ∨ ∃ z, Adj p z ∧ Adj z q

private def ConnectedP {n : ℕ} (c : Finset (Pt n)) : Prop :=
  c.Nonempty ∧ ∀ d : Finset (Pt n), d.Nonempty → d ⊆ c →
    (∀ p ∈ d, ∀ q ∈ c, NearP p q → q ∈ d) → d = c

private def GoodP {n : ℕ} (c : Finset (Pt n)) : Prop :=
  ∀ p : Pt n, ∃ q, Adj p q ∧ (q ∈ c ↔ p ∈ c)

private def winP (n r t : ℕ) : Finset (Pt n) :=
  Finset.univ.filter fun p : Pt n =>
    r ≤ p.1.val ∧ p.1.val < r + (n - 3) ∧ t ≤ p.2.val ∧ p.2.val < t + (n - 3)

private def ValidCluster {n : ℕ} (c : Finset (Pt n)) : Prop :=
  ConnectedP c ∧ c.card ≤ 4 ∧ GoodP c

private def ClustersNear {n : ℕ} (c d : Finset (Pt n)) : Prop :=
  ∃ p ∈ c, ∃ q ∈ d, NearP p q

private lemma adj_symm {n : ℕ} {p q : Pt n} (h : Adj p q) : Adj q p := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

private lemma adj_ne {n : ℕ} {p q : Pt n} (h : Adj p q) : p ≠ q := by
  intro heq; subst heq
  rcases h with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega

private lemma adj_iff_l1 {n : ℕ} (p q : Pt n) :
    Adj p q ↔ Int.natAbs ((p.1.val : ℤ) - q.1.val) + Int.natAbs ((p.2.val : ℤ) - q.2.val) = 1 := by
  constructor
  · intro h
    rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · have : p.1.val = q.1.val := congrArg Fin.val h1; omega
    · have : p.1.val = q.1.val := congrArg Fin.val h1; omega
    · have : p.2.val = q.2.val := congrArg Fin.val h1; omega
    · have : p.2.val = q.2.val := congrArg Fin.val h1; omega
  · intro h
    by_cases h1 : p.1.val = q.1.val
    · left
      exact ⟨Fin.ext h1, by omega⟩
    · right
      have h2 : p.2.val = q.2.val := by omega
      exact ⟨Fin.ext h2, by omega⟩

private lemma nearP_iff_l1 {n : ℕ} (p q : Pt n) :
    NearP p q ↔ Int.natAbs ((p.1.val : ℤ) - q.1.val) + Int.natAbs ((p.2.val : ℤ) - q.2.val) ≤ 2 := by
  constructor
  · intro h
    rcases h with rfl | h | ⟨z, h1, h2⟩
    · simp
    · rw [adj_iff_l1] at h; omega
    · rw [adj_iff_l1] at h1 h2; omega
  · intro h
    have hp1 := p.1.isLt; have hp2 := p.2.isLt
    have hq1 := q.1.isLt; have hq2 := q.2.isLt
    by_cases h0 : p = q
    · exact Or.inl h0
    by_cases h1 : Int.natAbs ((p.1.val : ℤ) - q.1.val) + Int.natAbs ((p.2.val : ℤ) - q.2.val) = 1
    · exact Or.inr (Or.inl ((adj_iff_l1 p q).mpr h1))
    right; right
    have h2 : Int.natAbs ((p.1.val : ℤ) - q.1.val) + Int.natAbs ((p.2.val : ℤ) - q.2.val) = 2 := by
      have : p.1.val ≠ q.1.val ∨ p.2.val ≠ q.2.val := by
        by_contra hc; push Not at hc; exact h0 (Prod.ext (Fin.ext hc.1) (Fin.ext hc.2))
      omega
    by_cases hr : p.1.val = q.1.val
    · refine ⟨(p.1, ⟨(p.2.val + q.2.val) / 2, by omega⟩), ?_, ?_⟩ <;>
        rw [adj_iff_l1] <;> dsimp <;> omega
    · by_cases hc : p.2.val = q.2.val
      · refine ⟨(⟨(p.1.val + q.1.val) / 2, by omega⟩, p.2), ?_, ?_⟩ <;>
          rw [adj_iff_l1] <;> dsimp <;> omega
      · refine ⟨(p.1, q.2), ?_, ?_⟩ <;> rw [adj_iff_l1] <;> dsimp <;> omega

private lemma nearP_refl {n : ℕ} (p : Pt n) : NearP p p := Or.inl rfl

private lemma nearP_symm {n : ℕ} {p q : Pt n} (h : NearP p q) : NearP q p := by
  rw [nearP_iff_l1] at h ⊢; omega

private lemma card_ge_two_of_good {n : ℕ} {c : Finset (Pt n)}
    (hne : c.Nonempty) (hg : GoodP c) : 2 ≤ c.card := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨q, hadj, hiff⟩ := hg p
  have hq : q ∈ c := hiff.mpr hp
  have hne' : p ≠ q := adj_ne hadj
  have hsub : ({p, q} : Finset (Pt n)) ⊆ c := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have := Finset.card_le_card hsub
  rw [Finset.card_pair hne'] at this
  exact this

private lemma l1_le_four_of_valid {n : ℕ} {c : Finset (Pt n)} (hv : ValidCluster c)
    {x y : Pt n} (hx : x ∈ c) (hy : y ∈ c) :
    Int.natAbs ((x.1.val : ℤ) - y.1.val) + Int.natAbs ((x.2.val : ℤ) - y.2.val) ≤ 4 := by
  obtain ⟨x', hxx', hiffx⟩ := hv.2.2 x
  have hx' : x' ∈ c := hiffx.mpr hx
  obtain ⟨y', hyy', hiffy⟩ := hv.2.2 y
  have hy' : y' ∈ c := hiffy.mpr hy
  rw [adj_iff_l1] at hxx' hyy'
  by_cases hinter : ({x, x'} : Finset (Pt n)) ∩ {y, y'} ≠ ∅
  · obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hinter
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with ⟨rfl | rfl, rfl | rfl⟩ <;> omega
  · have hdisj : Disjoint ({x, x'} : Finset (Pt n)) {y, y'} :=
      Finset.disjoint_iff_inter_eq_empty.mpr (not_not.mp hinter)
    have hsub : ({x, x'} : Finset (Pt n)) ∪ {y, y'} ⊆ c := by
      intro z hz
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with (rfl | rfl) | (rfl | rfl) <;> assumption
    have hcard4 : (({x, x'} : Finset (Pt n)) ∪ {y, y'}).card = 4 := by
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_pair (adj_ne ((adj_iff_l1 x x').mpr hxx')),
        Finset.card_pair (adj_ne ((adj_iff_l1 y y').mpr hyy'))]
    have hceq : ({x, x'} : Finset (Pt n)) ∪ {y, y'} = c :=
      Finset.eq_of_subset_of_card_le hsub (by have := hv.2.1; omega)
    have hne_d : ({x, x'} : Finset (Pt n)) ≠ c := by
      intro heq
      have hcard := congrArg Finset.card heq
      rw [Finset.card_pair (adj_ne ((adj_iff_l1 x x').mpr hxx')), ← hceq, hcard4] at hcard
      omega
    have hnotclosed : ¬ ∀ p ∈ ({x, x'} : Finset (Pt n)), ∀ q ∈ c, NearP p q → q ∈ ({x, x'} : Finset (Pt n)) := by
      intro hcl
      exact hne_d (hv.1.2 {x, x'} ⟨x, by simp⟩ (fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption) hcl)
    push Not at hnotclosed
    obtain ⟨p, hp, q, hqc, hnear, hqnot⟩ := hnotclosed
    rw [← hceq, Finset.mem_union] at hqc
    have hqy : q ∈ ({y, y'} : Finset (Pt n)) := hqc.resolve_left hqnot
    rw [nearP_iff_l1] at hnear
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hqy
    rcases hp with rfl | rfl <;> rcases hqy with rfl | rfl <;> omega

private lemma l1_le_two_of_card_le_three {n : ℕ} {c : Finset (Pt n)} (hv : ValidCluster c)
    (hc3 : c.card ≤ 3) {x y : Pt n} (hx : x ∈ c) (hy : y ∈ c) :
    Int.natAbs ((x.1.val : ℤ) - y.1.val) + Int.natAbs ((x.2.val : ℤ) - y.2.val) ≤ 2 := by
  obtain ⟨x', hxx', hiffx⟩ := hv.2.2 x
  have hx' : x' ∈ c := hiffx.mpr hx
  obtain ⟨y', hyy', hiffy⟩ := hv.2.2 y
  have hy' : y' ∈ c := hiffy.mpr hy
  rw [adj_iff_l1] at hxx' hyy'
  by_cases hinter : ({x, x'} : Finset (Pt n)) ∩ {y, y'} ≠ ∅
  · obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hinter
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with ⟨rfl | rfl, rfl | rfl⟩ <;> omega
  · exfalso
    have hdisj : Disjoint ({x, x'} : Finset (Pt n)) {y, y'} :=
      Finset.disjoint_iff_inter_eq_empty.mpr (not_not.mp hinter)
    have hsub : ({x, x'} : Finset (Pt n)) ∪ {y, y'} ⊆ c := by
      intro z hz
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with (rfl | rfl) | (rfl | rfl) <;> assumption
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_pair (adj_ne ((adj_iff_l1 x x').mpr hxx')),
      Finset.card_pair (adj_ne ((adj_iff_l1 y y').mpr hyy'))] at hle
    omega

private lemma l1_le_one_of_card_eq_two {n : ℕ} {c : Finset (Pt n)} (hv : ValidCluster c)
    (hc2 : c.card = 2) {x y : Pt n} (hx : x ∈ c) (hy : y ∈ c) :
    Int.natAbs ((x.1.val : ℤ) - y.1.val) + Int.natAbs ((x.2.val : ℤ) - y.2.val) ≤ 1 := by
  by_cases hxy : x = y
  · subst hxy; simp
  · obtain ⟨x', hxx', hiffx⟩ := hv.2.2 x
    have hx' : x' ∈ c := hiffx.mpr hx
    have hsub : ({x, y} : Finset (Pt n)) ⊆ c := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hceq : ({x, y} : Finset (Pt n)) = c :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hxy, hc2])
    rw [← hceq, Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl
    · exact absurd rfl (adj_ne hxx')
    · rw [adj_iff_l1] at hxx'; omega

private lemma valid_row_extremes {n : ℕ} {c : Finset (Pt n)} (hv : ValidCluster c)
    {a b : Pt n} (ha : a ∈ c) (hb : b ∈ c) (hgap : b.1.val = a.1.val + 4) :
    (∀ x ∈ c, x.2 = a.2) ∧ (∀ x ∈ c, a.1.val ≤ x.1.val ∧ x.1.val ≤ a.1.val + 4) ∧
    (c.filter fun x => x.1 = a.1).card = 1 ∧ (c.filter fun x => x.1 = b.1).card = 1 := by
  obtain ⟨a', haa', hiffa⟩ := hv.2.2 a
  have ha' : a' ∈ c := hiffa.mpr ha
  obtain ⟨b', hbb', hiffb⟩ := hv.2.2 b
  have hb' : b' ∈ c := hiffb.mpr hb
  rw [adj_iff_l1] at haa' hbb'
  have hab_l1 := l1_le_four_of_valid hv ha hb
  have hba_col : b.2 = a.2 := Fin.ext (by omega)
  have ha'_l1 := l1_le_four_of_valid hv ha' hb
  have hb'_l1 := l1_le_four_of_valid hv ha hb'
  have hdisj : Disjoint ({a, a'} : Finset (Pt n)) {b, b'} := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> omega
  have hsub : ({a, a'} : Finset (Pt n)) ∪ {b, b'} ⊆ c := by
    intro z hz
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (rfl | rfl) | (rfl | rfl) <;> assumption
  have hcard4 : (({a, a'} : Finset (Pt n)) ∪ {b, b'}).card = 4 := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_pair (adj_ne ((adj_iff_l1 a a').mpr haa')),
      Finset.card_pair (adj_ne ((adj_iff_l1 b b').mpr hbb'))]
  have hceq : ({a, a'} : Finset (Pt n)) ∪ {b, b'} = c :=
    Finset.eq_of_subset_of_card_le hsub (by have := hv.2.1; omega)
  have hne_d : ({a, a'} : Finset (Pt n)) ≠ c := by
    intro heq
    have hc := congrArg Finset.card heq
    rw [Finset.card_pair (adj_ne ((adj_iff_l1 a a').mpr haa'))] at hc
    rw [← hceq] at hc; omega
  have hnotclosed : ¬ ∀ p ∈ ({a, a'} : Finset (Pt n)), ∀ q ∈ c, NearP p q →
      q ∈ ({a, a'} : Finset (Pt n)) := by
    intro hcl
    exact hne_d (hv.1.2 {a, a'} ⟨a, by simp⟩ (fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption) hcl)
  push Not at hnotclosed
  obtain ⟨p, hp, q, hqc, hnear, hqnot⟩ := hnotclosed
  rw [← hceq, Finset.mem_union] at hqc
  have hqb : q ∈ ({b, b'} : Finset (Pt n)) := hqc.resolve_left hqnot
  rw [nearP_iff_l1] at hnear
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hqb
  have ha'r : a'.1.val = a.1.val + 1 ∧ a'.2 = a.2 := by
    rcases hp with rfl | rfl <;> rcases hqb with rfl | rfl
    · omega
    · omega
    · omega
    · exact ⟨by omega, Fin.ext (by omega)⟩
  have hb'r : b'.1.val = a.1.val + 3 ∧ b'.2 = a.2 := by
    rcases hp with rfl | rfl <;> rcases hqb with rfl | rfl
    · omega
    · omega
    · omega
    · exact ⟨by omega, Fin.ext (by omega)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [← hceq] at hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (rfl | rfl) | (rfl | rfl)
    · rfl
    · exact ha'r.2
    · exact hba_col
    · exact hb'r.2
  · intro x hx
    rw [← hceq] at hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (rfl | rfl) | (rfl | rfl) <;> omega
  · have : c.filter (fun x => x.1 = a.1) = {a} := by
      ext x
      rw [← hceq]
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨(rfl | rfl) | (rfl | rfl), heq⟩
        · rfl
        · have := congrArg Fin.val heq; omega
        · have := congrArg Fin.val heq; omega
        · have := congrArg Fin.val heq; omega
      · rintro rfl; exact ⟨Or.inl (Or.inl rfl), rfl⟩
    rw [this]; simp
  · have : c.filter (fun x => x.1 = b.1) = {b} := by
      ext x
      rw [← hceq]
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨(rfl | rfl) | (rfl | rfl), heq⟩
        · have := congrArg Fin.val heq; omega
        · have := congrArg Fin.val heq; omega
        · rfl
        · have := congrArg Fin.val heq; omega
      · rintro rfl; exact ⟨Or.inr (Or.inl rfl), rfl⟩
    rw [this]; simp

private lemma valid_row_span3_col {n : ℕ} {c : Finset (Pt n)} (hv : ValidCluster c)
    {a b : Pt n} (ha : a ∈ c) (hb : b ∈ c) (hgap : b.1.val = a.1.val + 3) :
    ∀ x ∈ c, ∀ y ∈ c, Int.natAbs ((x.2.val : ℤ) - y.2.val) ≤ 2 := by
  intro x hx y hy
  have hax := l1_le_four_of_valid hv ha hx
  have hbx := l1_le_four_of_valid hv hb hx
  have hay := l1_le_four_of_valid hv ha hy
  have hby := l1_le_four_of_valid hv hb hy
  have hab := l1_le_four_of_valid hv ha hb
  have hxy := l1_le_four_of_valid hv hx hy
  -- Notice: |x.1 - a.1| + |x.1 - b.1| >= 3, so |x.2 - a.2| + |x.2 - b.2| <= 5
  -- In fact if x.1 is between a.1 and b.1, let us just bound |x.2 - a.2| + |y.2 - a.2|?
  -- Wait: for (0,0),(0,1),(2,0),(3,0), col span is 1! Could col span be 2? E.g., (0,0),(0,1),(2,1),(3,1) -> col span 1; (0,0),(0,1),(2,2),(3,2) -> dist((0,1),(2,2))=3!
  -- Actually (0,0),(1,0),(2,1),(3,1) -> col span 1! What about (0,0),(1,0),(3,0),(3,1)? col span 1!
  -- Wait: l1_le_four gives |x.2 - a.2| <= 4 - |x.1 - a.1| and |x.2 - b.2| <= 4 - |x.1 - b.1|,
  -- and |a.2 - b.2| <= 1 (from hab!), so 2 * |x.2 - a.2| <= |x.2 - a.2| + |x.2 - b.2| + |b.2 - a.2| <= (8 - 3) + 1 = 6 => |x.2 - a.2| <= 3!
  -- Wait: can |x.2 - y.2| > 2? Check via {a,a'} U {b,b'}!
  by_cases hle2 : Int.natAbs ((x.2.val : ℤ) - y.2.val) ≤ 2
  · exact hle2
  · exfalso
    -- Since |x.2 - y.2| >= 3 and |x.1 - y.1| + |x.2 - y.2| <= 4, we have |x.1 - y.1| <= 1 and |x.2 - y.2| <= 4!
    -- Even simpler: pick x' adj x, y' adj y; we know |a.2 - b.2| <= 1, so from hax,hbx:
    -- |x.1 - a.1| + |x.1 - b.1| >= 3 and |x.2 - a.2| + |x.2 - b.2| <= 5.
    -- If x.2 != a.2 and |x.2 - y.2| >= 3, then one of |x.2 - a.2|, |y.2 - a.2| is >= 2!
    -- Actually, any 4-element cluster with |b.1 - a.1| = 3 has |x.2 - y.2| <= 2:
    -- Because pick a' adj a and b' adj b! They are disjoint? Wait: a' and b' could be adjacent, still {a,a'} disjoint from {b,b'} since |a.1 - b.1| = 3!
    obtain ⟨a', haa', hiffa⟩ := hv.2.2 a
    have ha' : a' ∈ c := hiffa.mpr ha
    obtain ⟨b', hbb', hiffb⟩ := hv.2.2 b
    have hb' : b' ∈ c := hiffb.mpr hb
    rw [adj_iff_l1] at haa' hbb'
    have hdisj : Disjoint ({a, a'} : Finset (Pt n)) {b, b'} := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> omega
    have hsub : ({a, a'} : Finset (Pt n)) ∪ {b, b'} ⊆ c := by
      intro z hz
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with (rfl | rfl) | (rfl | rfl) <;> assumption
    have hcard4 : (({a, a'} : Finset (Pt n)) ∪ {b, b'}).card = 4 := by
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_pair (adj_ne ((adj_iff_l1 a a').mpr haa')),
        Finset.card_pair (adj_ne ((adj_iff_l1 b b').mpr hbb'))]
    have hceq : ({a, a'} : Finset (Pt n)) ∪ {b, b'} = c :=
      Finset.eq_of_subset_of_card_le hsub (by have := hv.2.1; omega)
    rw [← hceq] at hx hy
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx hy
    -- Also |a.2 - b.2| <= 1, |a'.2 - a.2| <= 1, |b'.2 - b.2| <= 1, so ALL 4 points have col within 2 of each other
    -- EXCEPT possibly |a'.2 - b'.2| = 3 if a'.2 = a.2 - 1, b.2 = a.2 + 1, b'.2 = b.2 + 1!
    -- In that case a'.1 = a.1, b'.1 = b.1 = a.1 + 3, so |a'.1 - b'.1| + |a'.2 - b'.2| = 3 + 3 = 6 > 4, contradicting l1_le_four!
    have h1 := l1_le_four_of_valid hv ha' hb'
    have h2 := l1_le_four_of_valid hv ha' hb
    have h3 := l1_le_four_of_valid hv ha hb'
    have hab2 : Int.natAbs ((a.2.val : ℤ) - b.2.val) ≤ 1 := by
      clear hax hbx hay hby hxy haa' hbb' hdisj hsub hcard4 hceq h1 h2 h3; omega
    have haa'2 : Int.natAbs ((a.2.val : ℤ) - a'.2.val) ≤ 1 := by
      clear hax hbx hay hby hab hxy hbb' hdisj hsub hcard4 hceq h1 h2 h3; omega
    have hbb'2 : Int.natAbs ((b.2.val : ℤ) - b'.2.val) ≤ 1 := by
      clear hax hbx hay hby hab hxy haa' hdisj hsub hcard4 hceq h1 h2 h3; omega
    have ha'b2 : Int.natAbs ((a'.2.val : ℤ) - b.2.val) ≤ 2 := by
      clear hax hbx hay hby hab hxy haa' hbb' hdisj hsub hcard4 hceq h1 h2 h3; omega
    have hab'2 : Int.natAbs ((a.2.val : ℤ) - b'.2.val) ≤ 2 := by
      clear hax hbx hay hby hab hxy haa' hbb' hdisj hsub hcard4 hceq h1 h2 h3; omega
    have ha'b'2 : Int.natAbs ((a'.2.val : ℤ) - b'.2.val) ≤ 2 := by
      clear hax hbx hay hby hab hxy hdisj hsub hcard4 hceq h2 h3 ha'b2 hab'2
      by_cases hc : Int.natAbs ((a'.2.val : ℤ) - b'.2.val) ≤ 2
      · exact hc
      · exfalso
        have ha'1 : a'.1.val = a.1.val := by omega
        have hb'1 : b'.1.val = b.1.val := by omega
        omega
    clear hax hbx hay hby hab hxy haa' hbb' hdisj hsub hcard4 hceq h1 h2 h3 hgap
    rcases hx with (rfl | rfl) | (rfl | rfl) <;> rcases hy with (rfl | rfl) | (rfl | rfl) <;>
      first | simp | exact hab2 | exact haa'2 | exact hbb'2 | exact ha'b2 | exact hab'2 | exact ha'b'2 |
        (rw [← Int.natAbs_neg, neg_sub]; first | exact hab2 | exact haa'2 | exact hbb'2 | exact ha'b2 | exact hab'2 | exact ha'b'2) |
        (omega)

private lemma axis_window_of_spread {n : ℕ} (hn : 12 ≤ n) (s : Finset ℕ) (hs : s.Nonempty)
    (hlt : ∀ x ∈ s, x < n) (hsp : ∀ x ∈ s, ∀ y ∈ s, x ≤ y + 8) :
    ∃ r ≤ 3, ∀ x ∈ s, r ≤ x ∧ x < r + (n - 3) := by
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image s id hs
  refine ⟨min 3 u, by omega, fun x hx => ?_⟩
  have h1 := hmin x hx
  have h2 := hsp x hx u hu
  have h3 := hlt x hx
  dsimp at h1
  omega

private lemma swap_valid {n : ℕ} {c : Finset (Pt n)} (hv : ValidCluster c) :
    ValidCluster (c.image Prod.swap) := by
  have hadj_swap : ∀ p q : Pt n, Adj (Prod.swap p) (Prod.swap q) ↔ Adj p q := by
    intro p q; rw [adj_iff_l1, adj_iff_l1]; dsimp [Prod.swap]; omega
  have hnear_swap : ∀ p q : Pt n, NearP (Prod.swap p) (Prod.swap q) ↔ NearP p q := by
    intro p q; rw [nearP_iff_l1, nearP_iff_l1]; dsimp [Prod.swap]; omega
  refine ⟨⟨hv.1.1.image Prod.swap, ?_⟩, ?_, ?_⟩
  · intro d hd hsub hcl
    let d' := d.image Prod.swap
    have hd'ne : d'.Nonempty := hd.image Prod.swap
    have hd'sub : d' ⊆ c := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp (hsub hy)
      have : Prod.swap y = z := by rw [← hzy]; cases z; rfl
      rw [this]; exact hz
    have hd'eq : d' = c := hv.1.2 d' hd'ne hd'sub (by
      intro p hp q hq hnpq
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
      have hqim : Prod.swap q ∈ c.image Prod.swap := Finset.mem_image.mpr ⟨q, hq, rfl⟩
      have hn' : NearP y (Prod.swap q) := by
        have := (hnear_swap y (Prod.swap q)).mp
        rw [Prod.swap_swap] at this
        exact this hnpq
      have hmem := hcl y hy (Prod.swap q) hqim hn'
      exact Finset.mem_image.mpr ⟨Prod.swap q, hmem, Prod.swap_swap q⟩)
    calc
      d = d'.image Prod.swap := by
        ext x; simp only [d', Finset.mem_image]
        constructor
        · intro hx; exact ⟨Prod.swap x, ⟨x, hx, rfl⟩, Prod.swap_swap x⟩
        · rintro ⟨y, ⟨z, hz, rfl⟩, hzx⟩; rw [Prod.swap_swap] at hzx; subst hzx; exact hz
      _ = c.image Prod.swap := by rw [hd'eq]
  · exact Finset.card_image_le.trans hv.2.1
  · intro p
    obtain ⟨q, hq, hiff⟩ := hv.2.2 (Prod.swap p)
    refine ⟨Prod.swap q, ?_, ?_⟩
    · have := (hadj_swap (Prod.swap p) q).mpr hq
      rwa [Prod.swap_swap] at this
    · simp only [Finset.mem_image]
      constructor
      · rintro ⟨z, hz, hzq⟩
        have hz' : z = q := by have := congrArg Prod.swap hzq; simpa using this
        subst hz'
        exact ⟨Prod.swap p, hiff.mp hz, Prod.swap_swap p⟩
      · rintro ⟨z, hz, hzp⟩
        have hz' : z = Prod.swap p := by have := congrArg Prod.swap hzp; simpa using this
        subst hz'
        exact ⟨q, hiff.mpr hz, rfl⟩

private lemma near_sum_card_le_four_row {n : ℕ} (hn : 12 ≤ n)
    {c₁ c₂ : Finset (Pt n)} (hv₁ : ValidCluster c₁) (hv₂ : ValidCluster c₂)
    (hnear : ClustersNear c₁ c₂)
    (hw : ∀ r ≤ 3, ∀ t ≤ 3, (c₁ ∩ winP n r t).card + (c₂ ∩ winP n r t).card ≤ 4)
    (hrow_ge : ∃ a ∈ c₁ ∪ c₂, ∃ b ∈ c₁ ∪ c₂, a.1.val + 9 ≤ b.1.val) : False := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hnear
  rw [nearP_iff_l1] at hpq
  obtain ⟨a, ha, b, hb, hab⟩ := hrow_ge
  -- Any pair in c₁ has l1 ≤ 4 (≤ 2 if card ≤ 3), same for c₂
  have hsp₁ : ∀ x ∈ c₁, ∀ y ∈ c₁, Int.natAbs ((x.1.val : ℤ) - y.1.val) ≤ 4 :=
    fun x hx y hy => by have := l1_le_four_of_valid hv₁ hx hy; omega
  have hsp₂ : ∀ x ∈ c₂, ∀ y ∈ c₂, Int.natAbs ((x.1.val : ℤ) - y.1.val) ≤ 4 :=
    fun x hx y hy => by have := l1_le_four_of_valid hv₂ hx hy; omega
  have h14 : c₁.card = 4 := by
    by_contra hne
    have hle3 : c₁.card ≤ 3 := by have := hv₁.2.1; omega
    have hsp₁' : ∀ x ∈ c₁, ∀ y ∈ c₁, Int.natAbs ((x.1.val : ℤ) - y.1.val) ≤ 2 :=
      fun x hx y hy => by have := l1_le_two_of_card_le_three hv₁ hle3 hx hy; omega
    rcases Finset.mem_union.mp ha with ha1 | ha2 <;> rcases Finset.mem_union.mp hb with hb1 | hb2
    · have := hsp₁' a ha1 b hb1; omega
    · have := hsp₁' a ha1 p hp; have := hsp₂ q hq b hb2; omega
    · have := hsp₂ a ha2 q hq; have := hsp₁' p hp b hb1; omega
    · have := hsp₂ a ha2 b hb2; omega
  have h24 : c₂.card = 4 := by
    by_contra hne
    have hle3 : c₂.card ≤ 3 := by have := hv₂.2.1; omega
    have hsp₂' : ∀ x ∈ c₂, ∀ y ∈ c₂, Int.natAbs ((x.1.val : ℤ) - y.1.val) ≤ 2 :=
      fun x hx y hy => by have := l1_le_two_of_card_le_three hv₂ hle3 hx hy; omega
    rcases Finset.mem_union.mp ha with ha1 | ha2 <;> rcases Finset.mem_union.mp hb with hb1 | hb2
    · have := hsp₁ a ha1 b hb1; omega
    · have := hsp₁ a ha1 p hp; have := hsp₂' q hq b hb2; omega
    · have := hsp₂' a ha2 q hq; have := hsp₁ p hp b hb1; omega
    · have := hsp₂' a ha2 b hb2; omega
  -- a and b must lie in different clusters, and both clusters have row span ≥ 3!
  have hrow_diff_clusters : (a ∈ c₁ ∧ b ∈ c₂) ∨ (a ∈ c₂ ∧ b ∈ c₁) := by
    rcases Finset.mem_union.mp ha with ha1 | ha2 <;> rcases Finset.mem_union.mp hb with hb1 | hb2
    · have := hsp₁ a ha1 b hb1; omega
    · exact Or.inl ⟨ha1, hb2⟩
    · exact Or.inr ⟨ha2, hb1⟩
    · have := hsp₂ a ha2 b hb2; omega
  -- Bound col span of c₁ ∪ c₂ by ≤ 8!
  have hcol_span1 : ∀ x ∈ c₁, ∀ y ∈ c₁, Int.natAbs ((x.2.val : ℤ) - y.2.val) ≤ 2 := by
    rcases hrow_diff_clusters with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
    · have hgap : 3 ≤ Int.natAbs ((p.1.val : ℤ) - a.1.val) := by
        have := hsp₂ q hq b hb2; omega
      have hgap' : p.1.val = a.1.val + 3 ∨ p.1.val = a.1.val + 4 := by
        have := hsp₁ a ha1 p hp; have := hsp₂ q hq b hb2; omega
      rcases hgap' with h3 | h4
      · exact valid_row_span3_col hv₁ ha1 hp h3
      · intro x hx y hy
        have hcol := (valid_row_extremes hv₁ ha1 hp h4).1
        rw [hcol x hx, hcol y hy]; simp
    · have hgap' : b.1.val = p.1.val + 3 ∨ b.1.val = p.1.val + 4 := by
        have := hsp₁ p hp b hb1; have := hsp₂ a ha2 q hq; omega
      rcases hgap' with h3 | h4
      · exact valid_row_span3_col hv₁ hp hb1 h3
      · intro x hx y hy
        have hcol := (valid_row_extremes hv₁ hp hb1 h4).1
        rw [hcol x hx, hcol y hy]; simp
  have hcol_span2 : ∀ x ∈ c₂, ∀ y ∈ c₂, Int.natAbs ((x.2.val : ℤ) - y.2.val) ≤ 2 := by
    rcases hrow_diff_clusters with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
    · have hgap' : b.1.val = q.1.val + 3 ∨ b.1.val = q.1.val + 4 := by
        have := hsp₁ a ha1 p hp; have := hsp₂ q hq b hb2; omega
      rcases hgap' with h3 | h4
      · exact valid_row_span3_col hv₂ hq hb2 h3
      · intro x hx y hy
        have hcol := (valid_row_extremes hv₂ hq hb2 h4).1
        rw [hcol x hx, hcol y hy]; simp
    · have hgap' : q.1.val = a.1.val + 3 ∨ q.1.val = a.1.val + 4 := by
        have := hsp₁ p hp b hb1; have := hsp₂ a ha2 q hq; omega
      rcases hgap' with h3 | h4
      · exact valid_row_span3_col hv₂ ha2 hq h3
      · intro x hx y hy
        have hcol := (valid_row_extremes hv₂ ha2 hq h4).1
        rw [hcol x hx, hcol y hy]; simp
  have hcols_spread : ∀ x ∈ (c₁ ∪ c₂).image (fun u => u.2.val),
      ∀ y ∈ (c₁ ∪ c₂).image (fun u => u.2.val), x ≤ y + 8 := by
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    rcases Finset.mem_union.mp hu with hu1 | hu2 <;> rcases Finset.mem_union.mp hv with hv1 | hv2
    · have := hcol_span1 u hu1 v hv1; omega
    · have := hcol_span1 u hu1 p hp; have := hcol_span2 q hq v hv2; omega
    · have := hcol_span2 u hu2 q hq; have := hcol_span1 p hp v hv1; omega
    · have := hcol_span2 u hu2 v hv2; omega
  obtain ⟨t, ht, hcol_in⟩ := axis_window_of_spread hn
    ((c₁ ∪ c₂).image (fun u => u.2.val))
    (Finset.Nonempty.image (hv₁.1.1.mono Finset.subset_union_left) _)
    (fun x hx => by obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx; exact u.2.isLt)
    hcols_spread
  -- Now pick the row window r!
  obtain ⟨u₀, hu₀, hmin_u⟩ := Finset.exists_min_image (c₁ ∪ c₂) (fun x => x.1.val)
    (hv₁.1.1.mono Finset.subset_union_left)
  obtain ⟨u₁, hu₁, hmax_u⟩ := Finset.exists_max_image (c₁ ∪ c₂) (fun x => x.1.val)
    (hv₁.1.1.mono Finset.subset_union_left)
  have hspan_lo : u₀.1.val + 9 ≤ u₁.1.val := by
    have := hmin_u a ha; have := hmax_u b hb; omega
  have hspan_hi : u₁.1.val ≤ u₀.1.val + 10 := by
    rcases Finset.mem_union.mp hu₀ with hu01 | hu02 <;> rcases Finset.mem_union.mp hu₁ with hu11 | hu12
    · have := hsp₁ u₀ hu01 u₁ hu11; omega
    · have := hsp₁ u₀ hu01 p hp; have := hsp₂ q hq u₁ hu12; omega
    · have := hsp₂ u₀ hu02 q hq; have := hsp₁ p hp u₁ hu11; omega
    · have := hsp₂ u₀ hu02 u₁ hu12; omega
  -- Take r = min 3 (u₀.1.val + 1). Since u₁.1.val < n and u₁.1.val ≥ u₀.1.val + 9, we have u₀.1.val + 1 ≤ n - 9.
  -- Every cell x ∈ c₁ ∪ c₂ with x.1.val ≠ u₀.1.val and x.1.val ≠ u₁.1.val (when u₁.1.val = u₀.1.val + 10) lies in winP n r t!
  let r := min 3 (u₀.1.val + 1)
  have hr3 : r ≤ 3 := min_le_left _ _
  -- Check how many cells of c₁ and c₂ lie OUTSIDE winP n r t!
  -- Actually, if u₀.1.val + 1 ≤ 3 (i.e. u₀.1.val ≤ 2), then r = u₀.1.val + 1, so:
  --   r + (n - 3) = u₀.1.val + n - 2 ≥ u₀.1.val + 10!
  -- Wait: if n ≥ 13, u₀.1.val + n - 2 ≥ u₀.1.val + 11 > u₁.1.val!
  -- If n = 12, r + 9 = u₀.1.val + 10, so ONLY row u₀.1.val and (if u₁.1.val = u₀.1.val + 10) row u₁.1.val are outside!
  -- If u₀.1.val ≥ 3, then r = 3, so r ≤ u₀.1.val ≤ x.1.val and r + (n - 3) = n > x.1.val -> ALL 8 cells are inside!
  have hcol_all : ∀ x ∈ c₁ ∪ c₂, t ≤ x.2.val ∧ x.2.val < t + (n - 3) :=
    fun x hx => hcol_in x.2.val (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  by_cases hu0_ge3 : 3 ≤ u₀.1.val
  · have hr_eq : r = 3 := min_eq_left (by omega)
    have hsub1 : c₁ ⊆ winP n r t := by
      intro x hx
      have h1 := hmin_u x (Finset.mem_union_left _ hx)
      have h2 := hcol_all x (Finset.mem_union_left _ hx)
      have hlt := x.1.isLt
      simp only [winP, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hsub2 : c₂ ⊆ winP n r t := by
      intro x hx
      have h1 := hmin_u x (Finset.mem_union_right _ hx)
      have h2 := hcol_all x (Finset.mem_union_right _ hx)
      have hlt := x.1.isLt
      simp only [winP, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hbound := hw r hr3 t ht
    rw [Finset.inter_eq_left.mpr hsub1, Finset.inter_eq_left.mpr hsub2, h14, h24] at hbound
    omega
  · have hr_eq : r = u₀.1.val + 1 := min_eq_right (by omega)
    -- Every cell of c₁ not in row u₀.1 and not in row (u₀.1 + 10) is in winP n r t!
    have hmiss : ∀ c : Finset (Pt n), c ⊆ c₁ ∪ c₂ →
        c.card ≤ (c ∩ winP n r t).card + (c.filter fun x => x.1.val = u₀.1.val).card +
          (c.filter fun x => x.1.val = u₀.1.val + 10).card := by
      intro c hc
      have hsub : c ⊆ (c ∩ winP n r t) ∪ (c.filter fun x => x.1.val = u₀.1.val) ∪
          (c.filter fun x => x.1.val = u₀.1.val + 10) := by
        intro x hx
        by_cases h0 : x.1.val = u₀.1.val
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h0⟩))
        by_cases h10 : x.1.val = u₀.1.val + 10
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h10⟩)
        apply Finset.mem_union_left; apply Finset.mem_union_left
        refine Finset.mem_inter.mpr ⟨hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have h1 := hmin_u x (hc hx)
        have h2 := hmax_u x (hc hx)
        have h3 := hcol_all x (hc hx)
        omega
      have hcard := Finset.card_le_card hsub
      have hu1 := Finset.card_union_le ((c ∩ winP n r t) ∪ (c.filter fun x => x.1.val = u₀.1.val))
        (c.filter fun x => x.1.val = u₀.1.val + 10)
      have hu2 := Finset.card_union_le (c ∩ winP n r t) (c.filter fun x => x.1.val = u₀.1.val)
      omega
    -- Wait: u₀ lies in ONE cluster (say c₁ or c₂), and the other cluster cannot touch row u₀.1.val!
    -- Even better: bound (c₁.filter (x.1 = u₀.1)).card + (c₂.filter (x.1 = u₀.1)).card ≤ 2 (and ≤ 1 if u₁.1 = u₀.1 + 10)!
    have hm1 := hmiss c₁ Finset.subset_union_left
    have hm2 := hmiss c₂ Finset.subset_union_right
    have hbound := hw r hr3 t ht
    by_cases h10 : u₁.1.val = u₀.1.val + 10
    · -- Both clusters have row span = 4!
      have hu01_diff : (u₀ ∈ c₁ ∧ u₁ ∈ c₂) ∨ (u₀ ∈ c₂ ∧ u₁ ∈ c₁) := by
        rcases Finset.mem_union.mp hu₀ with h1 | h2 <;> rcases Finset.mem_union.mp hu₁ with h3 | h4
        · have := hsp₁ u₀ h1 u₁ h3; omega
        · exact Or.inl ⟨h1, h4⟩
        · exact Or.inr ⟨h2, h3⟩
        · have := hsp₂ u₀ h2 u₁ h4; omega
      rcases hu01_diff with ⟨hu01, hu12⟩ | ⟨hu02, hu11⟩
      · have hp1 : p.1.val = u₀.1.val + 4 := by
          have := hsp₁ u₀ hu01 p hp; have := hsp₂ q hq u₁ hu12; omega
        have hq1 : u₁.1.val = q.1.val + 4 := by
          have := hsp₁ u₀ hu01 p hp; have := hsp₂ q hq u₁ hu12; omega
        have he1 := valid_row_extremes hv₁ hu01 hp hp1
        have he2 := valid_row_extremes hv₂ hq hu12 hq1
        have hc1_0 : (c₁.filter fun x => x.1.val = u₀.1.val).card = 1 := by
          convert he1.2.2.1 using 2; ext x; simp [Fin.ext_iff]
        have hc1_10 : (c₁.filter fun x => x.1.val = u₀.1.val + 10).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x hx; have := he1.2.1 x hx; omega
        have hc2_0 : (c₂.filter fun x => x.1.val = u₀.1.val).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x hx; have := he2.2.1 x hx; omega
        have hc2_10 : (c₂.filter fun x => x.1.val = u₀.1.val + 10).card = 1 := by
          convert he2.2.2.2 using 2; ext x; simp [Fin.ext_iff, h10]
        omega
      · have hq1 : q.1.val = u₀.1.val + 4 := by
          have := hsp₂ u₀ hu02 q hq; have := hsp₁ p hp u₁ hu11; omega
        have hp1 : u₁.1.val = p.1.val + 4 := by
          have := hsp₂ u₀ hu02 q hq; have := hsp₁ p hp u₁ hu11; omega
        have he2 := valid_row_extremes hv₂ hu02 hq hq1
        have he1 := valid_row_extremes hv₁ hp hu11 hp1
        have hc2_0 : (c₂.filter fun x => x.1.val = u₀.1.val).card = 1 := by
          convert he2.2.2.1 using 2; ext x; simp [Fin.ext_iff]
        have hc2_10 : (c₂.filter fun x => x.1.val = u₀.1.val + 10).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x hx; have := he2.2.1 x hx; omega
        have hc1_0 : (c₁.filter fun x => x.1.val = u₀.1.val).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x hx; have := he1.2.1 x hx; omega
        have hc1_10 : (c₁.filter fun x => x.1.val = u₀.1.val + 10).card = 1 := by
          convert he1.2.2.2 using 2; ext x; simp [Fin.ext_iff, h10]
        omega
    · -- u₁.1.val = u₀.1.val + 9! So NO cell has x.1.val = u₀.1.val + 10!
      have hno10_1 : (c₁.filter fun x => x.1.val = u₀.1.val + 10).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx; have := hmax_u x (Finset.mem_union_left _ hx); omega
      have hno10_2 : (c₂.filter fun x => x.1.val = u₀.1.val + 10).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx; have := hmax_u x (Finset.mem_union_right _ hx); omega
      -- And in row u₀.1.val, one of c₁, c₂ has 0 cells (its cells are at ≥ u₀.1 + 5), and the other has ≤ 3 cells (in fact ≤ 2 since it has a cell at u₀.1 + 3 or +4)!
      have hu01_diff : (u₀ ∈ c₁ ∧ u₁ ∈ c₂) ∨ (u₀ ∈ c₂ ∧ u₁ ∈ c₁) := by
        rcases Finset.mem_union.mp hu₀ with h1 | h2 <;> rcases Finset.mem_union.mp hu₁ with h3 | h4
        · have := hsp₁ u₀ h1 u₁ h3; omega
        · exact Or.inl ⟨h1, h4⟩
        · exact Or.inr ⟨h2, h3⟩
        · have := hsp₂ u₀ h2 u₁ h4; omega
      rcases hu01_diff with ⟨hu01, hu12⟩ | ⟨hu02, hu11⟩
      · have hc2_0 : (c₂.filter fun x => x.1.val = u₀.1.val).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x hx; have := hsp₂ x hx u₁ hu12; omega
        have hp_gt : p.1.val ≠ u₀.1.val := by
          have := hsp₂ q hq u₁ hu12; omega
        have hc1_lt : (c₁.filter fun x => x.1.val = u₀.1.val).card ≤ 3 := by
          have hss : c₁.filter (fun x => x.1.val = u₀.1.val) ⊂ c₁ := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
            have hpm : p ∈ c₁.filter (fun x => x.1.val = u₀.1.val) := heq.symm ▸ hp
            exact hp_gt (Finset.mem_filter.mp hpm).2
          have := Finset.card_lt_card hss; omega
        omega
      · have hc1_0 : (c₁.filter fun x => x.1.val = u₀.1.val).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x hx; have := hsp₁ x hx u₁ hu11; omega
        have hq_gt : q.1.val ≠ u₀.1.val := by
          have := hsp₁ p hp u₁ hu11; omega
        have hc2_lt : (c₂.filter fun x => x.1.val = u₀.1.val).card ≤ 3 := by
          have hss : c₂.filter (fun x => x.1.val = u₀.1.val) ⊂ c₂ := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
            have hqm : q ∈ c₂.filter (fun x => x.1.val = u₀.1.val) := heq.symm ▸ hq
            exact hq_gt (Finset.mem_filter.mp hqm).2
          have := Finset.card_lt_card hss; omega
        omega

private lemma near_sum_card_le_four {n : ℕ} (hn : 12 ≤ n)
    {c₁ c₂ : Finset (Pt n)} (hv₁ : ValidCluster c₁) (hv₂ : ValidCluster c₂)
    (hnear : ClustersNear c₁ c₂)
    (hw : ∀ r ≤ 3, ∀ t ≤ 3, (c₁ ∩ winP n r t).card + (c₂ ∩ winP n r t).card ≤ 4) :
    c₁.card = 2 ∧ c₂.card = 2 := by
  have hge1 : 2 ≤ c₁.card := card_ge_two_of_good hv₁.1.1 hv₁.2.2
  have hge2 : 2 ≤ c₂.card := card_ge_two_of_good hv₂.1.1 hv₂.2.2
  suffices hsum : c₁.card + c₂.card ≤ 4 by omega
  by_cases hrow : ∀ a ∈ c₁ ∪ c₂, ∀ b ∈ c₁ ∪ c₂, b.1.val ≤ a.1.val + 8
  · by_cases hcol : ∀ a ∈ c₁ ∪ c₂, ∀ b ∈ c₁ ∪ c₂, b.2.val ≤ a.2.val + 8
    · obtain ⟨r, hr, hrin⟩ := axis_window_of_spread hn
        ((c₁ ∪ c₂).image fun x => x.1.val)
        (Finset.Nonempty.image (hv₁.1.1.mono Finset.subset_union_left) _)
        (fun x hx => by obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx; exact u.1.isLt)
        (fun x hx y hy => by
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
          exact hrow v hv u hu)
      obtain ⟨t, ht, htin⟩ := axis_window_of_spread hn
        ((c₁ ∪ c₂).image fun x => x.2.val)
        (Finset.Nonempty.image (hv₁.1.1.mono Finset.subset_union_left) _)
        (fun x hx => by obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx; exact u.2.isLt)
        (fun x hx y hy => by
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
          exact hcol v hv u hu)
      have hsub1 : c₁ ⊆ winP n r t := by
        intro x hx
        have h1 := hrin x.1.val (Finset.mem_image.mpr ⟨x, Finset.mem_union_left _ hx, rfl⟩)
        have h2 := htin x.2.val (Finset.mem_image.mpr ⟨x, Finset.mem_union_left _ hx, rfl⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1, h1.2, h2.1, h2.2⟩
      have hsub2 : c₂ ⊆ winP n r t := by
        intro x hx
        have h1 := hrin x.1.val (Finset.mem_image.mpr ⟨x, Finset.mem_union_right _ hx, rfl⟩)
        have h2 := htin x.2.val (Finset.mem_image.mpr ⟨x, Finset.mem_union_right _ hx, rfl⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1, h1.2, h2.1, h2.2⟩
      have hbound := hw r hr t ht
      rw [Finset.inter_eq_left.mpr hsub1, Finset.inter_eq_left.mpr hsub2] at hbound
      exact hbound
    · exfalso
      push Not at hcol
      obtain ⟨a, ha, b, hb, hab⟩ := hcol
      have hswap_near : ClustersNear (c₁.image Prod.swap) (c₂.image Prod.swap) := by
        obtain ⟨p, hp, q, hq, hpq⟩ := hnear
        refine ⟨Prod.swap p, Finset.mem_image.mpr ⟨p, hp, rfl⟩,
          Prod.swap q, Finset.mem_image.mpr ⟨q, hq, rfl⟩, ?_⟩
        rw [nearP_iff_l1] at hpq ⊢; dsimp [Prod.swap]; omega
      have hswap_w : ∀ r ≤ 3, ∀ t ≤ 3,
          (c₁.image Prod.swap ∩ winP n r t).card + (c₂.image Prod.swap ∩ winP n r t).card ≤ 4 := by
        intro r hr t ht
        have heq : ∀ c : Finset (Pt n),
            (c.image Prod.swap ∩ winP n r t).card = (c ∩ winP n t r).card := by
          intro c
          have hbi : c.image Prod.swap ∩ winP n r t = (c ∩ winP n t r).image Prod.swap := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_image, winP, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨y, hy, rfl⟩, h1, h2, h3, h4⟩
              exact ⟨y, ⟨hy, h3, h4, h1, h2⟩, rfl⟩
            · rintro ⟨y, ⟨hy, h1, h2, h3, h4⟩, rfl⟩
              exact ⟨⟨y, hy, rfl⟩, h3, h4, h1, h2⟩
          rw [hbi, Finset.card_image_of_injective _ Prod.swap_injective]
        rw [heq c₁, heq c₂]
        exact hw t ht r hr
      apply near_sum_card_le_four_row hn (swap_valid hv₁) (swap_valid hv₂) hswap_near hswap_w
      refine ⟨Prod.swap a, ?_, Prod.swap b, ?_, by dsimp [Prod.swap]; omega⟩
      · rcases Finset.mem_union.mp ha with h | h
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, h, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, h, rfl⟩)
      · rcases Finset.mem_union.mp hb with h | h
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b, h, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, h, rfl⟩)
  · exfalso
    push Not at hrow
    obtain ⟨a, ha, b, hb, hab⟩ := hrow
    exact near_sum_card_le_four_row hn hv₁ hv₂ hnear hw ⟨a, ha, b, hb, by omega⟩

private lemma no_near_triple {n : ℕ} (hn : 12 ≤ n)
    {c₁ c₂ c₃ : Finset (Pt n)} (hv₁ : ValidCluster c₁) (hv₂ : ValidCluster c₂) (hv₃ : ValidCluster c₃)
    (h12 : ClustersNear c₁ c₂) (h23 : ClustersNear c₂ c₃)
    (hw : ∀ r ≤ 3, ∀ t ≤ 3,
      (c₁ ∩ winP n r t).card + (c₂ ∩ winP n r t).card + (c₃ ∩ winP n r t).card ≤ 4) : False := by
  have hw12 : ∀ r ≤ 3, ∀ t ≤ 3, (c₁ ∩ winP n r t).card + (c₂ ∩ winP n r t).card ≤ 4 :=
    fun r hr t ht => by have := hw r hr t ht; omega
  have hw23 : ∀ r ≤ 3, ∀ t ≤ 3, (c₂ ∩ winP n r t).card + (c₃ ∩ winP n r t).card ≤ 4 :=
    fun r hr t ht => by have := hw r hr t ht; omega
  obtain ⟨hc1, hc2⟩ := near_sum_card_le_four hn hv₁ hv₂ h12 hw12
  obtain ⟨_, hc3⟩ := near_sum_card_le_four hn hv₂ hv₃ h23 hw23
  obtain ⟨p₁, hp₁, q₁, hq₁, hpq₁⟩ := h12
  obtain ⟨p₂, hp₂, q₂, hq₂, hpq₂⟩ := h23
  rw [nearP_iff_l1] at hpq₁ hpq₂
  have hsp1 := fun (x : Pt n) (hx : x ∈ c₁) (y : Pt n) (hy : y ∈ c₁) => l1_le_one_of_card_eq_two hv₁ hc1 hx hy
  have hsp2 := fun (x : Pt n) (hx : x ∈ c₂) (y : Pt n) (hy : y ∈ c₂) => l1_le_one_of_card_eq_two hv₂ hc2 hx hy
  have hsp3 := fun (x : Pt n) (hx : x ∈ c₃) (y : Pt n) (hy : y ∈ c₃) => l1_le_one_of_card_eq_two hv₃ hc3 hx hy
  let U := c₁ ∪ c₂ ∪ c₃
  have htri : ∀ {a b c d₁ d₂ : ℕ},
      Int.natAbs ((a : ℤ) - b) ≤ d₁ → Int.natAbs ((b : ℤ) - c) ≤ d₂ →
      Int.natAbs ((a : ℤ) - c) ≤ d₁ + d₂ := fun h1 h2 => by omega
  have hsym : ∀ {a b d : ℕ},
      Int.natAbs ((a : ℤ) - b) ≤ d → Int.natAbs ((b : ℤ) - a) ≤ d := fun h => by omega
  have h12_r : Int.natAbs ((p₁.1.val : ℤ) - q₁.1.val) ≤ 2 := by omega
  have h12_c : Int.natAbs ((p₁.2.val : ℤ) - q₁.2.val) ≤ 2 := by omega
  have h23_r : Int.natAbs ((p₂.1.val : ℤ) - q₂.1.val) ≤ 2 := by omega
  have h23_c : Int.natAbs ((p₂.2.val : ℤ) - q₂.2.val) ≤ 2 := by omega
  have hq1p2_r : Int.natAbs ((q₁.1.val : ℤ) - p₂.1.val) ≤ 1 := by
    have := hsp2 q₁ hq₁ p₂ hp₂; omega
  have hq1p2_c : Int.natAbs ((q₁.2.val : ℤ) - p₂.2.val) ≤ 1 := by
    have := hsp2 q₁ hq₁ p₂ hp₂; omega
  have h13_r : Int.natAbs ((p₁.1.val : ℤ) - q₂.1.val) ≤ 5 :=
    htri h12_r (htri hq1p2_r h23_r)
  have h13_c : Int.natAbs ((p₁.2.val : ℤ) - q₂.2.val) ≤ 5 :=
    htri h12_c (htri hq1p2_c h23_c)
  have hU_sp : ∀ x ∈ U, ∀ y ∈ U,
      Int.natAbs ((x.1.val : ℤ) - y.1.val) ≤ 7 ∧ Int.natAbs ((x.2.val : ℤ) - y.2.val) ≤ 7 := by
    intro x hx y hy
    simp only [U, Finset.mem_union] at hx hy
    rcases hx with (hx1 | hx2) | hx3 <;> rcases hy with (hy1 | hy2) | hy3
    · have h := hsp1 x hx1 y hy1
      exact ⟨(Nat.le_trans (Nat.le_add_right _ _) h).trans (by decide),
             (Nat.le_trans (Nat.le_add_left _ _) h).trans (by decide)⟩
    · have h1 := hsp1 x hx1 p₁ hp₁; have h2 := hsp2 q₁ hq₁ y hy2
      exact ⟨(htri (Nat.le_trans (Nat.le_add_right _ _) h1) (htri h12_r (Nat.le_trans (Nat.le_add_right _ _) h2))).trans (by decide),
             (htri (Nat.le_trans (Nat.le_add_left _ _) h1) (htri h12_c (Nat.le_trans (Nat.le_add_left _ _) h2))).trans (by decide)⟩
    · have h1 := hsp1 x hx1 p₁ hp₁; have h3 := hsp3 q₂ hq₂ y hy3
      exact ⟨htri (Nat.le_trans (Nat.le_add_right _ _) h1) (htri h13_r (Nat.le_trans (Nat.le_add_right _ _) h3)),
             htri (Nat.le_trans (Nat.le_add_left _ _) h1) (htri h13_c (Nat.le_trans (Nat.le_add_left _ _) h3))⟩
    · have h2 := hsp2 x hx2 q₁ hq₁; have h1 := hsp1 p₁ hp₁ y hy1
      exact ⟨(htri (Nat.le_trans (Nat.le_add_right _ _) h2) (htri (hsym h12_r) (Nat.le_trans (Nat.le_add_right _ _) h1))).trans (by decide),
             (htri (Nat.le_trans (Nat.le_add_left _ _) h2) (htri (hsym h12_c) (Nat.le_trans (Nat.le_add_left _ _) h1))).trans (by decide)⟩
    · have h := hsp2 x hx2 y hy2
      exact ⟨(Nat.le_trans (Nat.le_add_right _ _) h).trans (by decide),
             (Nat.le_trans (Nat.le_add_left _ _) h).trans (by decide)⟩
    · have h2 := hsp2 x hx2 p₂ hp₂; have h3 := hsp3 q₂ hq₂ y hy3
      exact ⟨(htri (Nat.le_trans (Nat.le_add_right _ _) h2) (htri h23_r (Nat.le_trans (Nat.le_add_right _ _) h3))).trans (by decide),
             (htri (Nat.le_trans (Nat.le_add_left _ _) h2) (htri h23_c (Nat.le_trans (Nat.le_add_left _ _) h3))).trans (by decide)⟩
    · have h3 := hsp3 x hx3 q₂ hq₂; have h1 := hsp1 p₁ hp₁ y hy1
      exact ⟨htri (Nat.le_trans (Nat.le_add_right _ _) h3) (htri (hsym h13_r) (Nat.le_trans (Nat.le_add_right _ _) h1)),
             htri (Nat.le_trans (Nat.le_add_left _ _) h3) (htri (hsym h13_c) (Nat.le_trans (Nat.le_add_left _ _) h1))⟩
    · have h3 := hsp3 x hx3 q₂ hq₂; have h2 := hsp2 p₂ hp₂ y hy2
      exact ⟨(htri (Nat.le_trans (Nat.le_add_right _ _) h3) (htri (hsym h23_r) (Nat.le_trans (Nat.le_add_right _ _) h2))).trans (by decide),
             (htri (Nat.le_trans (Nat.le_add_left _ _) h3) (htri (hsym h23_c) (Nat.le_trans (Nat.le_add_left _ _) h2))).trans (by decide)⟩
    · have h := hsp3 x hx3 y hy3
      exact ⟨(Nat.le_trans (Nat.le_add_right _ _) h).trans (by decide),
             (Nat.le_trans (Nat.le_add_left _ _) h).trans (by decide)⟩
  have hUne : U.Nonempty := hv₁.1.1.mono (Finset.subset_union_left.trans Finset.subset_union_left)
  obtain ⟨r, hr, hrin⟩ := axis_window_of_spread hn
    (U.image fun x => x.1.val) (hUne.image _)
    (fun x hx => by obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx; exact u.1.isLt)
    (fun x hx y hy => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      have := (hU_sp u hu v hv).1; omega)
  obtain ⟨t, ht, htin⟩ := axis_window_of_spread hn
    (U.image fun x => x.2.val) (hUne.image _)
    (fun x hx => by obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx; exact u.2.isLt)
    (fun x hx y hy => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      have := (hU_sp u hu v hv).2; omega)
  have hsubU : U ⊆ winP n r t := by
    intro x hx
    have h1 := hrin x.1.val (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    have h2 := htin x.2.val (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1, h1.2, h2.1, h2.2⟩
  have hsub1 : c₁ ⊆ winP n r t :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans hsubU
  have hsub2 : c₂ ⊆ winP n r t :=
    (Finset.subset_union_right.trans Finset.subset_union_left).trans hsubU
  have hsub3 : c₃ ⊆ winP n r t :=
    Finset.subset_union_right.trans hsubU
  have hbound := hw r hr t ht
  rw [Finset.inter_eq_left.mpr hsub1, Finset.inter_eq_left.mpr hsub2,
    Finset.inter_eq_left.mpr hsub3, hc1, hc2, hc3] at hbound
  omega

/-! ### Part 3: Normalized Shapes, Zone Modes, Cluster Classes, and Bijection -/

private def ShapeAdj (p q : Fin 5 × Fin 5) : Prop :=
  Int.natAbs ((p.1.val : ℤ) - q.1.val) + Int.natAbs ((p.2.val : ℤ) - q.2.val) = 1

private def ShapeNear (p q : Fin 5 × Fin 5) : Prop :=
  Int.natAbs ((p.1.val : ℤ) - q.1.val) + Int.natAbs ((p.2.val : ℤ) - q.2.val) ≤ 2

private def ShapeConnected (sh : Finset (Fin 5 × Fin 5)) : Prop :=
  sh.Nonempty ∧ ∀ d : Finset (Fin 5 × Fin 5), d.Nonempty → d ⊆ sh →
    (∀ p ∈ d, ∀ q ∈ sh, ShapeNear p q → q ∈ d) → d = sh

private def ShapeGoodInt (sh : Finset (Fin 5 × Fin 5)) : Prop :=
  ∀ p ∈ sh, ∃ q ∈ sh, ShapeAdj p q

private abbrev Shape :=
  {sh : Finset (Fin 5 × Fin 5) //
    sh.Nonempty ∧ sh.card ≤ 4 ∧
    (∃ p ∈ sh, p.1.val = 0) ∧ (∃ p ∈ sh, p.2.val = 0) ∧
    ShapeConnected sh ∧ ShapeGoodInt sh}

private def shapeH (sh : Shape) : ℕ :=
  sh.val.sup (fun p => p.1.val)

private def shapeW (sh : Shape) : ℕ :=
  sh.val.sup (fun p => p.2.val)

private lemma shapeH_le_four (sh : Shape) : shapeH sh ≤ 4 := by
  exact Finset.sup_le fun p _ => by omega

private lemma shapeW_le_four (sh : Shape) : shapeW sh ≤ 4 := by
  exact Finset.sup_le fun p _ => by omega

private lemma shapeH_mem (sh : Shape) : ∃ p ∈ sh.val, p.1.val = shapeH sh := by
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image sh.val (fun p => p.1.val) sh.property.1
  refine ⟨p, hp, le_antisymm (Finset.le_sup (f := fun q : Fin 5 × Fin 5 => q.1.val) hp)
    (Finset.sup_le fun q hq => hmax q hq)⟩

private lemma shapeW_mem (sh : Shape) : ∃ p ∈ sh.val, p.2.val = shapeW sh := by
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image sh.val (fun p => p.2.val) sh.property.1
  refine ⟨p, hp, le_antisymm (Finset.le_sup (f := fun q : Fin 5 × Fin 5 => q.2.val) hp)
    (Finset.sup_le fun q hq => hmax q hq)⟩

private lemma shape_card_ge_two (sh : Shape) : 2 ≤ sh.val.card := by
  obtain ⟨p, hp⟩ := sh.property.1
  obtain ⟨q, hq, hadj⟩ := sh.property.2.2.2.2.2 p hp
  have hne : p ≠ q := by
    intro h; subst h; simp [ShapeAdj] at hadj
  have hsub : ({p, q} : Finset (Fin 5 × Fin 5)) ⊆ sh.val := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have := Finset.card_le_card hsub
  rwa [Finset.card_pair hne] at this

private lemma shapeH_le_one_of_card_two (sh : Shape) (h2 : sh.val.card = 2) : shapeH sh ≤ 1 := by
  apply Finset.sup_le
  intro p hp
  obtain ⟨p0, hp0, hp0z⟩ := sh.property.2.2.1
  by_cases hpeq : p = p0
  · subst hpeq; omega
  · obtain ⟨q, hq, hadj⟩ := sh.property.2.2.2.2.2 p0 hp0
    have hsub : ({p0, p} : Finset (Fin 5 × Fin 5)) ⊆ sh.val := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have heq : ({p0, p} : Finset (Fin 5 × Fin 5)) = sh.val :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (Ne.symm hpeq), h2])
    rw [← heq, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · simp [ShapeAdj] at hadj
    · unfold ShapeAdj at hadj; omega

private lemma shapeW_le_one_of_card_two (sh : Shape) (h2 : sh.val.card = 2) : shapeW sh ≤ 1 := by
  apply Finset.sup_le
  intro p hp
  obtain ⟨p0, hp0, hp0z⟩ := sh.property.2.2.2.1
  by_cases hpeq : p = p0
  · subst hpeq; omega
  · obtain ⟨q, hq, hadj⟩ := sh.property.2.2.2.2.2 p0 hp0
    have hsub : ({p0, p} : Finset (Fin 5 × Fin 5)) ⊆ sh.val := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have heq : ({p0, p} : Finset (Fin 5 × Fin 5)) = sh.val :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (Ne.symm hpeq), h2])
    rw [← heq, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · simp [ShapeAdj] at hadj
    · unfold ShapeAdj at hadj; omega

private inductive ZoneMode
  | T0 | T1 | T2 | F | B2 | B1 | B0
  deriving DecidableEq

private instance : Fintype ZoneMode where
  elems := {.T0, .T1, .T2, .F, .B2, .B1, .B0}
  complete := by intro x; cases x <;> simp

private def dof1D : ZoneMode → ℕ
  | .F => 1
  | _ => 0

private def inWin1D (r : Fin 4) (m : ZoneMode) (h dy : ℕ) : Bool :=
  match m with
  | .T0 => decide (r.val ≤ dy)
  | .T1 => decide (r.val ≤ 1 + dy)
  | .T2 => decide (r.val ≤ 2 + dy)
  | .F => true
  | .B2 => decide (dy < h + r.val)
  | .B1 => decide (dy + 1 < h + r.val)
  | .B0 => decide (dy + 2 < h + r.val)

private def cornerOk (sh : Shape) (rm cm : ZoneMode) : Prop :=
  (rm = .T0 ∧ cm = .T0 → ((0, 0) : Fin 5 × Fin 5) ∈ sh.val ∨
    ¬ (((0, 1) : Fin 5 × Fin 5) ∈ sh.val ∧ ((1, 0) : Fin 5 × Fin 5) ∈ sh.val)) ∧
  (rm = .T0 ∧ cm = .B0 → (∃ p ∈ sh.val, p.1.val = 0 ∧ p.2.val = shapeW sh) ∨
    ¬ ((∃ p ∈ sh.val, p.1.val = 1 ∧ p.2.val = shapeW sh) ∧
       (∃ p ∈ sh.val, p.1.val = 0 ∧ p.2.val + 1 = shapeW sh))) ∧
  (rm = .B0 ∧ cm = .T0 → (∃ p ∈ sh.val, p.1.val = shapeH sh ∧ p.2.val = 0) ∨
    ¬ ((∃ p ∈ sh.val, p.1.val = shapeH sh ∧ p.2.val = 1) ∧
       (∃ p ∈ sh.val, p.1.val + 1 = shapeH sh ∧ p.2.val = 0))) ∧
  (rm = .B0 ∧ cm = .B0 → (∃ p ∈ sh.val, p.1.val = shapeH sh ∧ p.2.val = shapeW sh) ∨
    ¬ ((∃ p ∈ sh.val, p.1.val + 1 = shapeH sh ∧ p.2.val = shapeW sh) ∧
       (∃ p ∈ sh.val, p.1.val = shapeH sh ∧ p.2.val + 1 = shapeW sh)))

private abbrev ClusterClass :=
  {τ : Shape × ZoneMode × ZoneMode // cornerOk τ.1 τ.2.1 τ.2.2}

private def classSh (τ : ClusterClass) : Shape := τ.val.1
private def classRM (τ : ClusterClass) : ZoneMode := τ.val.2.1
private def classCM (τ : ClusterClass) : ZoneMode := τ.val.2.2
private def classDof (τ : ClusterClass) : ℕ := dof1D (classRM τ) + dof1D (classCM τ)

private def weightMat (τ : ClusterClass) (r t : Fin 4) : ℕ :=
  ((classSh τ).val.filter fun p =>
    inWin1D r (classRM τ) (shapeH (classSh τ)) p.1.val &&
    inWin1D t (classCM τ) (shapeW (classSh τ)) p.2.val).card

private abbrev dom1D (n : ℕ) (m : ZoneMode) (h : ℕ) : Type :=
  match m with
  | .F => {x : ℕ // 3 ≤ x ∧ x + h ≤ n - 4}
  | _ => Unit

private noncomputable instance instFintypeDom1D (n : ℕ) (m : ZoneMode) (h : ℕ) :
    Fintype (dom1D n m h) := by
  cases m with
  | F =>
    change Fintype {x : ℕ // 3 ≤ x ∧ x + h ≤ n - 4}
    exact Fintype.ofEquiv {x : Finset.range n // 3 ≤ x.val ∧ x.val + h ≤ n - 4}
      { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, hx⟩
        invFun := fun ⟨x, hx⟩ => ⟨⟨x, Finset.mem_range.mpr (by omega)⟩, hx⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  | T0 => exact inferInstanceAs (Fintype Unit)
  | T1 => exact inferInstanceAs (Fintype Unit)
  | T2 => exact inferInstanceAs (Fintype Unit)
  | B2 => exact inferInstanceAs (Fintype Unit)
  | B1 => exact inferInstanceAs (Fintype Unit)
  | B0 => exact inferInstanceAs (Fintype Unit)

private def base1D (n : ℕ) (m : ZoneMode) (h : ℕ) : dom1D n m h → ℕ :=
  match m with
  | .T0 => fun _ => 0
  | .T1 => fun _ => 1
  | .T2 => fun _ => 2
  | .F => fun x => x.val
  | .B2 => fun _ => n - 3 - h
  | .B1 => fun _ => n - 2 - h
  | .B0 => fun _ => n - 1 - h

private lemma mode_eq_T0_of_base1D_zero {n : ℕ} (hn : 12 ≤ n) {m : ZoneMode} {h : ℕ}
    (hh : h ≤ 4) {x : dom1D n m h} (hb : base1D n m h x = 0) : m = .T0 := by
  cases m with
  | T0 => rfl
  | F => have := x.property; dsimp [base1D] at hb; omega
  | _ => dsimp [base1D] at hb; omega

private lemma mode_eq_B0_of_base1D_top {n : ℕ} (hn : 12 ≤ n) {m : ZoneMode} {h : ℕ}
    (hh : h ≤ 4) {x : dom1D n m h} (hb : base1D n m h x + h = n - 1) : m = .B0 := by
  cases m with
  | B0 => rfl
  | F => have := x.property; dsimp [base1D] at hb; omega
  | _ => dsimp [base1D] at hb; omega

private lemma base1D_bounds {n : ℕ} (hn : 12 ≤ n) (m : ZoneMode) {h : ℕ} (hh : h ≤ 4)
    (x : dom1D n m h) : base1D n m h x + h < n := by
  cases m with
  | F => have := x.property; dsimp [base1D]; omega
  | _ => dsimp [base1D]; omega

private lemma base1D_inWin_iff {n : ℕ} (hn : 12 ≤ n) (m : ZoneMode) {h dy : ℕ}
    (hh : h ≤ 4) (hdy : dy ≤ h) (x : dom1D n m h) (r : Fin 4) :
    (r.val ≤ base1D n m h x + dy ∧ base1D n m h x + dy < r.val + (n - 3)) ↔
      inWin1D r m h dy = true := by
  have hr := r.isLt
  cases m <;> dsimp [base1D, inWin1D]
  · simp; omega
  · simp; omega
  · simp; omega
  · have hx := x.property; simp; omega
  · simp; omega
  · simp; omega
  · simp; omega

private lemma dof_weight_bound (τ : ClusterClass) :
    4 * classDof τ ≤
      weightMat τ 0 0 + weightMat τ 0 3 + weightMat τ 3 0 + weightMat τ 3 3 := by
  have hge2 : 2 ≤ (classSh τ).val.card := shape_card_ge_two (classSh τ)
  have hcover : ∀ p ∈ (classSh τ).val,
      (inWin1D 0 (classRM τ) (shapeH (classSh τ)) p.1.val = true ∨
       inWin1D 3 (classRM τ) (shapeH (classSh τ)) p.1.val = true) ∧
      (inWin1D 0 (classCM τ) (shapeW (classSh τ)) p.2.val = true ∨
       inWin1D 3 (classCM τ) (shapeW (classSh τ)) p.2.val = true) := by
    intro p hp
    have h1 : p.1.val ≤ shapeH (classSh τ) := Finset.le_sup (f := fun q : Fin 5 × Fin 5 => q.1.val) hp
    have h2 : p.2.val ≤ shapeW (classSh τ) := Finset.le_sup (f := fun q : Fin 5 × Fin 5 => q.2.val) hp
    constructor
    · cases hrm : classRM τ <;> simp [inWin1D] <;> omega
    · cases hcm : classCM τ <;> simp [inWin1D] <;> omega
  have hcard_eq : ∀ r t : Fin 4, weightMat τ r t =
      ∑ p ∈ (classSh τ).val,
        if inWin1D r (classRM τ) (shapeH (classSh τ)) p.1.val = true ∧
           inWin1D t (classCM τ) (shapeW (classSh τ)) p.2.val = true then 1 else 0 := by
    intro r t
    unfold weightMat
    rw [Finset.card_filter]
    congr 1; ext p; simp [Bool.and_eq_true]
  rw [hcard_eq 0 0, hcard_eq 0 3, hcard_eq 3 0, hcard_eq 3 3,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hpt : ∀ p ∈ (classSh τ).val,
      2 * classDof τ ≤
        (if inWin1D 0 (classRM τ) (shapeH (classSh τ)) p.1.val = true ∧
            inWin1D 0 (classCM τ) (shapeW (classSh τ)) p.2.val = true then 1 else 0) +
        (if inWin1D 0 (classRM τ) (shapeH (classSh τ)) p.1.val = true ∧
            inWin1D 3 (classCM τ) (shapeW (classSh τ)) p.2.val = true then 1 else 0) +
        (if inWin1D 3 (classRM τ) (shapeH (classSh τ)) p.1.val = true ∧
            inWin1D 0 (classCM τ) (shapeW (classSh τ)) p.2.val = true then 1 else 0) +
        (if inWin1D 3 (classRM τ) (shapeH (classSh τ)) p.1.val = true ∧
            inWin1D 3 (classCM τ) (shapeW (classSh τ)) p.2.val = true then 1 else 0) := by
    intro p hp
    obtain ⟨hr, hc⟩ := hcover p hp
    unfold classDof
    cases hrm : classRM τ <;> cases hcm : classCM τ <;>
      simp only [dof1D, hrm, hcm, inWin1D] at hr hc ⊢ <;>
      rcases hr with hr | hr <;> rcases hc with hc | hc <;>
      simp only [hr, hc, and_self, true_and, and_true, ↓reduceIte] <;>
      (try split_ifs) <;> omega
  calc
    4 * classDof τ = 2 * (2 * classDof τ) := by ring
    _ ≤ (classSh τ).val.card * (2 * classDof τ) := Nat.mul_le_mul_right _ hge2
    _ = ∑ _p ∈ (classSh τ).val, 2 * classDof τ := by simp
    _ ≤ _ := Finset.sum_le_sum hpt

private abbrev ClassDom (n : ℕ) (τ : ClusterClass) : Type :=
  dom1D n (classRM τ) (shapeH (classSh τ)) × dom1D n (classCM τ) (shapeW (classSh τ))

private def placeCluster {n : ℕ} (hn : 12 ≤ n) (τ : ClusterClass) (x : ClassDom n τ) :
    Finset (Pt n) :=
  let sh := classSh τ
  let r0 := base1D n (classRM τ) (shapeH sh) x.1
  let c0 := base1D n (classCM τ) (shapeW sh) x.2
  sh.val.attach.image fun p =>
    (⟨r0 + p.1.1.val, by
        have hb := base1D_bounds hn (classRM τ) (shapeH_le_four sh) x.1
        have hp : p.1.1.val ≤ shapeH sh := Finset.le_sup (f := fun q : Fin 5 × Fin 5 => q.1.val) p.2
        omega⟩,
     ⟨c0 + p.1.2.val, by
        have hb := base1D_bounds hn (classCM τ) (shapeW_le_four sh) x.2
        have hp : p.1.2.val ≤ shapeW sh := Finset.le_sup (f := fun q : Fin 5 × Fin 5 => q.2.val) p.2
        omega⟩)

private lemma mem_placeCluster {n : ℕ} (hn : 12 ≤ n) (τ : ClusterClass) (x : ClassDom n τ)
    (q : Pt n) :
    q ∈ placeCluster hn τ x ↔
      ∃ p ∈ (classSh τ).val,
        q.1.val = base1D n (classRM τ) (shapeH (classSh τ)) x.1 + p.1.val ∧
        q.2.val = base1D n (classCM τ) (shapeW (classSh τ)) x.2 + p.2.val := by
  unfold placeCluster
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩
  · rintro ⟨p, hp, h1, h2⟩
    refine ⟨p, hp, Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)⟩

private lemma card_placeCluster {n : ℕ} (hn : 12 ≤ n) (τ : ClusterClass) (x : ClassDom n τ) :
    (placeCluster hn τ x).card = (classSh τ).val.card := by
  unfold placeCluster
  rw [Finset.card_image_of_injective]
  · exact Finset.card_attach
  · intro a b hab
    have h1 := congrArg (fun u : Pt n => u.1.val) hab
    have h2 := congrArg (fun u : Pt n => u.2.val) hab
    dsimp at h1 h2
    exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

private lemma placeCluster_weight {n : ℕ} (hn : 12 ≤ n) (τ : ClusterClass) (x : ClassDom n τ)
    (r t : Fin 4) :
    (placeCluster hn τ x ∩ winP n r.val t.val).card = weightMat τ r t := by
  let sh := classSh τ
  let r0 := base1D n (classRM τ) (shapeH sh) x.1
  let c0 := base1D n (classCM τ) (shapeW sh) x.2
  have hsub : placeCluster hn τ x ∩ winP n r.val t.val =
      (sh.val.filter fun p =>
        inWin1D r (classRM τ) (shapeH sh) p.1.val &&
        inWin1D t (classCM τ) (shapeW sh) p.2.val).attach.image fun p =>
      (⟨r0 + p.1.1.val, by
          have hb := base1D_bounds hn (classRM τ) (shapeH_le_four sh) x.1
          have hp : p.1.1.val ≤ shapeH sh :=
            Finset.le_sup (f := fun q : Fin 5 × Fin 5 => q.1.val) (Finset.mem_filter.mp p.2).1
          omega⟩,
       ⟨c0 + p.1.2.val, by
          have hb := base1D_bounds hn (classCM τ) (shapeW_le_four sh) x.2
          have hp : p.1.2.val ≤ shapeW sh :=
            Finset.le_sup (f := fun q : Fin 5 × Fin 5 => q.2.val) (Finset.mem_filter.mp p.2).1
          omega⟩) := by
    ext q
    rw [Finset.mem_inter, mem_placeCluster]
    simp only [winP, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨p, hp, hq1, hq2⟩, hw1, hw2, hw3, hw4⟩
      have h1 : p.1.val ≤ shapeH sh := Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.1.val) hp
      have h2 : p.2.val ≤ shapeW sh := Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.2.val) hp
      refine ⟨p, ⟨hp, ?_, ?_⟩, Prod.ext (Fin.ext hq1.symm) (Fin.ext hq2.symm)⟩
      · exact (base1D_inWin_iff hn (classRM τ) (shapeH_le_four sh) h1 x.1 r).mp
          ⟨by rw [← hq1]; exact hw1, by rw [← hq1]; exact hw2⟩
      · exact (base1D_inWin_iff hn (classCM τ) (shapeW_le_four sh) h2 x.2 t).mp
          ⟨by rw [← hq2]; exact hw3, by rw [← hq2]; exact hw4⟩
    · rintro ⟨p, ⟨hp, hwr, hwt⟩, rfl⟩
      have h1 : p.1.val ≤ shapeH sh := Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.1.val) hp
      have h2 : p.2.val ≤ shapeW sh := Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.2.val) hp
      have hr' := (base1D_inWin_iff hn (classRM τ) (shapeH_le_four sh) h1 x.1 r).mpr hwr
      have ht' := (base1D_inWin_iff hn (classCM τ) (shapeW_le_four sh) h2 x.2 t).mpr hwt
      exact ⟨⟨p, hp, rfl, rfl⟩, hr'.1, hr'.2, ht'.1, ht'.2⟩
  rw [hsub, Finset.card_image_of_injective]
  · exact Finset.card_attach
  · intro a b hab
    have h1 := congrArg (fun u : Pt n => u.1.val) hab
    have h2 := congrArg (fun u : Pt n => u.2.val) hab
    dsimp at h1 h2
    exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

private lemma unoccupied_good_of_noncorner {n : ℕ} (hn : 12 ≤ n) {c : Finset (Pt n)}
    (hc4 : c.card ≤ 4) (hgint : ∀ p ∈ c, ∃ q ∈ c, Adj p q)
    {u : Pt n} (hu : u ∉ c)
    (hnc : ¬ ((u.1.val = 0 ∨ u.1.val + 1 = n) ∧ (u.2.val = 0 ∨ u.2.val + 1 = n))) :
    ∃ q, Adj u q ∧ q ∉ c := by
  classical
  by_contra hno
  push Not at hno
  -- u has at least 3 distinct ortho-neighbors, all in c!
  -- Each pair of ortho-neighbors of u is at L1 distance 2 (not adjacent).
  -- Let N be the finset of ortho-neighbors of u; N.card ≥ 3 and N ⊆ c.
  let N : Finset (Pt n) := Finset.univ.filter (fun q => Adj u q)
  have hNsub : N ⊆ c := fun q hq => hno q (Finset.mem_filter.mp hq).2
  have hNcard : 3 ≤ N.card := by
    have hu1 := u.1.isLt; have hu2 := u.2.isLt
    by_cases h1 : u.1.val = 0 ∨ u.1.val + 1 = n
    · have h2 : 0 < u.2.val ∧ u.2.val + 1 < n := by omega
      let q1 : Pt n := (u.1, ⟨u.2.val - 1, by omega⟩)
      let q2 : Pt n := (u.1, ⟨u.2.val + 1, by omega⟩)
      let q3 : Pt n := (⟨if u.1.val = 0 then 1 else n - 2, by split_ifs <;> omega⟩, u.2)
      have hsub3 : ({q1, q2, q3} : Finset (Pt n)) ⊆ N := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [adj_iff_l1]
        rcases hq with rfl | rfl | rfl <;> dsimp [q1, q2, q3] <;> (try split_ifs) <;> omega
      have hne12 : q1 ≠ q2 := by intro h; have := congrArg (fun x : Pt n => x.2.val) h; dsimp [q1, q2] at this; omega
      have hne13 : q1 ≠ q3 := by intro h; have := congrArg (fun x : Pt n => x.2.val) h; dsimp [q1, q3] at this; omega
      have hne23 : q2 ≠ q3 := by intro h; have := congrArg (fun x : Pt n => x.2.val) h; dsimp [q2, q3] at this; omega
      have := Finset.card_le_card hsub3
      rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23] at this
      exact this
    · have h1' : 0 < u.1.val ∧ u.1.val + 1 < n := by omega
      let q1 : Pt n := (⟨u.1.val - 1, by omega⟩, u.2)
      let q2 : Pt n := (⟨u.1.val + 1, by omega⟩, u.2)
      let q3 : Pt n := (u.1, ⟨if u.2.val = 0 then 1 else u.2.val - 1, by split_ifs <;> omega⟩)
      have hsub3 : ({q1, q2, q3} : Finset (Pt n)) ⊆ N := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [adj_iff_l1]
        rcases hq with rfl | rfl | rfl <;> dsimp [q1, q2, q3] <;> (try split_ifs) <;> omega
      have hne12 : q1 ≠ q2 := by intro h; have := congrArg (fun x : Pt n => x.1.val) h; dsimp [q1, q2] at this; omega
      have hne13 : q1 ≠ q3 := by intro h; have := congrArg (fun x : Pt n => x.1.val) h; dsimp [q1, q3] at this; omega
      have hne23 : q2 ≠ q3 := by intro h; have := congrArg (fun x : Pt n => x.1.val) h; dsimp [q2, q3] at this; omega
      have := Finset.card_le_card hsub3
      rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23] at this
      exact this
  -- No two elements of N are adjacent!
  have hN_no_adj : ∀ a ∈ N, ∀ b ∈ N, ¬ Adj a b := by
    intro a ha b hb hadj
    have hau := (adj_iff_l1 u a).mp (Finset.mem_filter.mp ha).2
    have hbu := (adj_iff_l1 u b).mp (Finset.mem_filter.mp hb).2
    have hab := (adj_iff_l1 a b).mp hadj
    omega
  -- So for every a ∈ N, its neighbor in c lies in c \ N!
  have hdiff_le : (c \ N).card ≤ 1 := by
    have := Finset.card_sdiff_add_card_eq_card hNsub; omega
  obtain ⟨a1, ha1⟩ : N.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w, hwc, ha1w⟩ := hgint a1 (hNsub ha1)
  have hw_not_N : w ∉ N := fun hwN => hN_no_adj a1 ha1 w hwN ha1w
  have hdiff_eq : c \ N = {w} := by
    have hmem : w ∈ c \ N := Finset.mem_sdiff.mpr ⟨hwc, hw_not_N⟩
    have hcard1 : (c \ N).card = 1 := le_antisymm hdiff_le (Finset.card_pos.mpr ⟨w, hmem⟩)
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
      rw [hz] at hmem hx
      simp only [Finset.mem_singleton] at hmem hx
      subst hmem; simp [hx]
    · rw [Finset.card_singleton, hcard1]
  -- Therefore EVERY a ∈ N is adjacent to w!
  have hall_w : ∀ a ∈ N, Adj a w := by
    intro a ha
    obtain ⟨z, hzc, haz⟩ := hgint a (hNsub ha)
    have hz_not_N : z ∉ N := fun hzN => hN_no_adj a ha z hzN haz
    have hzm : z ∈ c \ N := Finset.mem_sdiff.mpr ⟨hzc, hz_not_N⟩
    rw [hdiff_eq, Finset.mem_singleton] at hzm
    rwa [← hzm]
  -- Wait: u ≠ w (since u ∉ c and w ∈ c), and at most 2 cells can be adjacent to BOTH u and w!
  have huw : u ≠ w := fun h => hu (h ▸ hwc)
  have hN_le2 : N.card ≤ 2 := by
    by_cases h1 : u.1 = w.1
    · have hsub1 : N ⊆ {(u.1, ⟨(u.2.val + w.2.val) / 2, by have := u.2.isLt; have := w.2.isLt; omega⟩)} := by
        intro a ha
        have hau := (adj_iff_l1 u a).mp (Finset.mem_filter.mp ha).2
        have haw := (adj_iff_l1 a w).mp (hall_w a ha)
        have hne2 : u.2.val ≠ w.2.val := fun h => huw (Prod.ext h1 (Fin.ext h))
        have h1' : u.1.val = w.1.val := congrArg Fin.val h1
        rw [Finset.mem_singleton]
        exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      exact (Finset.card_le_card hsub1).trans (by simp)
    · by_cases h2 : u.2 = w.2
      · have hsub1 : N ⊆ {(⟨(u.1.val + w.1.val) / 2, by have := u.1.isLt; have := w.1.isLt; omega⟩, u.2)} := by
          intro a ha
          have hau := (adj_iff_l1 u a).mp (Finset.mem_filter.mp ha).2
          have haw := (adj_iff_l1 a w).mp (hall_w a ha)
          have hne1 : u.1.val ≠ w.1.val := fun h => h1 (Fin.ext h)
          have h2' : u.2.val = w.2.val := congrArg Fin.val h2
          rw [Finset.mem_singleton]
          exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        exact (Finset.card_le_card hsub1).trans (by simp)
      · have hsub2 : N ⊆ {(u.1, w.2), (w.1, u.2)} := by
          intro a ha
          have hau := (adj_iff_l1 u a).mp (Finset.mem_filter.mp ha).2
          have haw := (adj_iff_l1 a w).mp (hall_w a ha)
          have hne1 : u.1.val ≠ w.1.val := fun h => h1 (Fin.ext h)
          have hne2 : u.2.val ≠ w.2.val := fun h => h2 (Fin.ext h)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases ha1' : a.1.val = u.1.val
          · left; exact Prod.ext (Fin.ext ha1') (Fin.ext (by dsimp; omega))
          · right; exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        exact (Finset.card_le_card hsub2).trans (Finset.card_le_two)
  omega

private lemma placeCluster_valid {n : ℕ} (hn : 12 ≤ n) (τ : ClusterClass) (x : ClassDom n τ) :
    ValidCluster (placeCluster hn τ x) := by
  set sh := classSh τ with hshdef
  set r0 := base1D n (classRM τ) (shapeH sh) x.1 with hr0def
  set c0 := base1D n (classCM τ) (shapeW sh) x.2 with hc0def
  have hrm_b := base1D_bounds hn (classRM τ) (shapeH_le_four sh) x.1
  have hcm_b := base1D_bounds hn (classCM τ) (shapeW_le_four sh) x.2
  have hcard : (placeCluster hn τ x).card ≤ 4 := by
    rw [card_placeCluster]; exact sh.property.2.1
  have hgint : ∀ p ∈ placeCluster hn τ x, ∃ q ∈ placeCluster hn τ x, Adj p q := by
    intro p hp
    obtain ⟨a, ha, hp1, hp2⟩ := (mem_placeCluster hn τ x p).mp hp
    obtain ⟨b, hb, hab⟩ := sh.property.2.2.2.2.2 a ha
    have hb1 : b.1.val ≤ shapeH sh := Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.1.val) hb
    have hb2 : b.2.val ≤ shapeW sh := Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.2.val) hb
    let q : Pt n := (⟨r0 + b.1.val, by omega⟩, ⟨c0 + b.2.val, by omega⟩)
    refine ⟨q, (mem_placeCluster hn τ x q).mpr ⟨b, hb, rfl, rfl⟩, ?_⟩
    rw [adj_iff_l1]; unfold ShapeAdj at hab; dsimp [q]; rw [hp1, hp2, ← hr0def, ← hc0def]; omega
  refine ⟨⟨?_, ?_⟩, hcard, ?_⟩
  · obtain ⟨a, ha⟩ := sh.property.1
    have ha1 : a.1.val ≤ shapeH sh := Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.1.val) ha
    have ha2 : a.2.val ≤ shapeW sh := Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.2.val) ha
    exact ⟨(⟨r0 + a.1.val, by omega⟩, ⟨c0 + a.2.val, by omega⟩),
      (mem_placeCluster hn τ x _).mpr ⟨a, ha, rfl, rfl⟩⟩
  · intro d hd hsub hcl
    let d' : Finset (Fin 5 × Fin 5) :=
      sh.val.filter fun a => ∃ p ∈ d, p.1.val = r0 + a.1.val ∧ p.2.val = c0 + a.2.val
    have hd'ne : d'.Nonempty := by
      obtain ⟨p, hp⟩ := hd
      obtain ⟨a, ha, h1, h2⟩ := (mem_placeCluster hn τ x p).mp (hsub hp)
      exact ⟨a, Finset.mem_filter.mpr ⟨ha, p, hp, h1, h2⟩⟩
    have hd'eq : d' = sh.val := sh.property.2.2.2.2.1.2 d' hd'ne (Finset.filter_subset _ _) (by
      intro a ha b hb hnab
      obtain ⟨_, p, hp, hp1, hp2⟩ := Finset.mem_filter.mp ha
      have hb1 : b.1.val ≤ shapeH sh := Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.1.val) hb
      have hb2 : b.2.val ≤ shapeW sh := Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.2.val) hb
      let q : Pt n := (⟨r0 + b.1.val, by omega⟩, ⟨c0 + b.2.val, by omega⟩)
      have hqm : q ∈ placeCluster hn τ x := (mem_placeCluster hn τ x q).mpr ⟨b, hb, rfl, rfl⟩
      have hnpq : NearP p q := by rw [nearP_iff_l1]; unfold ShapeNear at hnab; dsimp [q]; omega
      exact Finset.mem_filter.mpr ⟨hb, q, hcl p hp q hqm hnpq, rfl, rfl⟩)
    apply Finset.Subset.antisymm hsub
    intro q hq
    obtain ⟨b, hb, hq1, hq2⟩ := (mem_placeCluster hn τ x q).mp hq
    rw [← hd'eq] at hb
    obtain ⟨_, p, hp, hp1, hp2⟩ := Finset.mem_filter.mp hb
    have : p = q := Prod.ext (Fin.ext (by rw [hp1, hq1])) (Fin.ext (by rw [hp2, hq2]))
    rwa [← this]
  · intro u
    by_cases hu : u ∈ placeCluster hn τ x
    · obtain ⟨q, hq, hadj⟩ := hgint u hu
      exact ⟨q, hadj, iff_of_true hq hu⟩
    · by_cases hcor : (u.1.val = 0 ∨ u.1.val + 1 = n) ∧ (u.2.val = 0 ∨ u.2.val + 1 = n)
      · obtain ⟨hc00, hc01, hc10, hc11⟩ := τ.property
        have hH4 := shapeH_le_four sh
        have hW4 := shapeW_le_four sh
        rcases hcor with ⟨hu1 | hu1, hu2 | hu2⟩
        · -- Corner (0, 0)
          have h10_or : (⟨0, by omega⟩, ⟨1, by omega⟩) ∉ placeCluster hn τ x ∨
              (⟨1, by omega⟩, ⟨0, by omega⟩) ∉ placeCluster hn τ x := by
            by_contra hboth; push Not at hboth
            obtain ⟨a, ha, ha1, ha2⟩ := (mem_placeCluster hn τ x _).mp hboth.1
            obtain ⟨b, hb, hb1, hb2⟩ := (mem_placeCluster hn τ x _).mp hboth.2
            dsimp at ha1 ha2 hb1 hb2
            rw [← hr0def] at ha1 hb1; rw [← hc0def] at ha2 hb2
            have hr0z : r0 = 0 := by omega
            have hc0z : c0 = 0 := by omega
            have hrm : classRM τ = .T0 := mode_eq_T0_of_base1D_zero hn hH4 hr0z
            have hcm : classCM τ = .T0 := mode_eq_T0_of_base1D_zero hn hW4 hc0z
            have ha_eq : a = (0, 1) := Prod.ext (Fin.ext (by change a.1.val = 0; omega)) (Fin.ext (by change a.2.val = 1; omega))
            have hb_eq : b = (1, 0) := Prod.ext (Fin.ext (by change b.1.val = 1; omega)) (Fin.ext (by change b.2.val = 0; omega))
            rcases hc00 ⟨hrm, hcm⟩ with h00 | hnot
            · exact hu ((mem_placeCluster hn τ x u).mpr ⟨(0, 0), h00, by rw [← hr0def]; change u.1.val = r0 + 0; omega, by rw [← hc0def]; change u.2.val = c0 + 0; omega⟩)
            · exact hnot ⟨ha_eq ▸ ha, hb_eq ▸ hb⟩
          rcases h10_or with h1 | h2
          · refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_, iff_of_false h1 hu⟩
            rw [adj_iff_l1]; dsimp; omega
          · refine ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), ?_, iff_of_false h2 hu⟩
            rw [adj_iff_l1]; dsimp; omega
        · -- Corner (0, n-1)
          have h_or : (⟨1, by omega⟩, ⟨n - 1, by omega⟩) ∉ placeCluster hn τ x ∨
              (⟨0, by omega⟩, ⟨n - 2, by omega⟩) ∉ placeCluster hn τ x := by
            by_contra hboth; push Not at hboth
            obtain ⟨a, ha, ha1, ha2⟩ := (mem_placeCluster hn τ x _).mp hboth.1
            obtain ⟨b, hb, hb1, hb2⟩ := (mem_placeCluster hn τ x _).mp hboth.2
            dsimp at ha1 ha2 hb1 hb2
            rw [← hr0def] at ha1 hb1; rw [← hc0def] at ha2 hb2
            have ha2_le : a.2.val ≤ shapeW sh := Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.2.val) ha
            have hb2_le : b.2.val ≤ shapeW sh := Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.2.val) hb
            have hr0z : r0 = 0 := by omega
            have hc0b : c0 + shapeW sh = n - 1 := by omega
            have hrm : classRM τ = .T0 := mode_eq_T0_of_base1D_zero hn hH4 hr0z
            have hcm : classCM τ = .B0 := mode_eq_B0_of_base1D_top hn hW4 hc0b
            rcases hc01 ⟨hrm, hcm⟩ with ⟨p, hp, hp1, hp2⟩ | hnot
            · change p.2.val = shapeW sh at hp2
              exact hu ((mem_placeCluster hn τ x u).mpr ⟨p, hp, by rw [← hr0def]; omega, by rw [← hc0def]; omega⟩)
            · exact hnot ⟨⟨a, ha, by omega, by change a.2.val = shapeW sh; omega⟩,
                ⟨b, hb, by omega, by change b.2.val + 1 = shapeW sh; omega⟩⟩
          rcases h_or with h1 | h2
          · refine ⟨(⟨1, by omega⟩, ⟨n - 1, by omega⟩), ?_, iff_of_false h1 hu⟩
            rw [adj_iff_l1]; dsimp; omega
          · refine ⟨(⟨0, by omega⟩, ⟨n - 2, by omega⟩), ?_, iff_of_false h2 hu⟩
            rw [adj_iff_l1]; dsimp; omega
        · -- Corner (n-1, 0)
          have h_or : (⟨n - 1, by omega⟩, ⟨1, by omega⟩) ∉ placeCluster hn τ x ∨
              (⟨n - 2, by omega⟩, ⟨0, by omega⟩) ∉ placeCluster hn τ x := by
            by_contra hboth; push Not at hboth
            obtain ⟨a, ha, ha1, ha2⟩ := (mem_placeCluster hn τ x _).mp hboth.1
            obtain ⟨b, hb, hb1, hb2⟩ := (mem_placeCluster hn τ x _).mp hboth.2
            dsimp at ha1 ha2 hb1 hb2
            rw [← hr0def] at ha1 hb1; rw [← hc0def] at ha2 hb2
            have ha1_le : a.1.val ≤ shapeH sh := Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.1.val) ha
            have hb1_le : b.1.val ≤ shapeH sh := Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.1.val) hb
            have hc0z : c0 = 0 := by omega
            have hr0b : r0 + shapeH sh = n - 1 := by omega
            have hrm : classRM τ = .B0 := mode_eq_B0_of_base1D_top hn hH4 hr0b
            have hcm : classCM τ = .T0 := mode_eq_T0_of_base1D_zero hn hW4 hc0z
            rcases hc10 ⟨hrm, hcm⟩ with ⟨p, hp, hp1, hp2⟩ | hnot
            · change p.1.val = shapeH sh at hp1
              exact hu ((mem_placeCluster hn τ x u).mpr ⟨p, hp, by rw [← hr0def]; omega, by rw [← hc0def]; omega⟩)
            · exact hnot ⟨⟨a, ha, by change a.1.val = shapeH sh; omega, by omega⟩,
                ⟨b, hb, by change b.1.val + 1 = shapeH sh; omega, by omega⟩⟩
          rcases h_or with h1 | h2
          · refine ⟨(⟨n - 1, by omega⟩, ⟨1, by omega⟩), ?_, iff_of_false h1 hu⟩
            rw [adj_iff_l1]; dsimp; omega
          · refine ⟨(⟨n - 2, by omega⟩, ⟨0, by omega⟩), ?_, iff_of_false h2 hu⟩
            rw [adj_iff_l1]; dsimp; omega
        · -- Corner (n-1, n-1)
          have h_or : (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∉ placeCluster hn τ x ∨
              (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩) ∉ placeCluster hn τ x := by
            by_contra hboth; push Not at hboth
            obtain ⟨a, ha, ha1, ha2⟩ := (mem_placeCluster hn τ x _).mp hboth.1
            obtain ⟨b, hb, hb1, hb2⟩ := (mem_placeCluster hn τ x _).mp hboth.2
            dsimp at ha1 ha2 hb1 hb2
            rw [← hr0def] at ha1 hb1; rw [← hc0def] at ha2 hb2
            have ha1_le : a.1.val ≤ shapeH sh := Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.1.val) ha
            have ha2_le : a.2.val ≤ shapeW sh := Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.2.val) ha
            have hb1_le : b.1.val ≤ shapeH sh := Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.1.val) hb
            have hb2_le : b.2.val ≤ shapeW sh := Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.2.val) hb
            have hr0b : r0 + shapeH sh = n - 1 := by omega
            have hc0b : c0 + shapeW sh = n - 1 := by omega
            have hrm : classRM τ = .B0 := mode_eq_B0_of_base1D_top hn hH4 hr0b
            have hcm : classCM τ = .B0 := mode_eq_B0_of_base1D_top hn hW4 hc0b
            rcases hc11 ⟨hrm, hcm⟩ with ⟨p, hp, hp1, hp2⟩ | hnot
            · change p.1.val = shapeH sh at hp1; change p.2.val = shapeW sh at hp2
              exact hu ((mem_placeCluster hn τ x u).mpr ⟨p, hp, by rw [← hr0def]; omega, by rw [← hc0def]; omega⟩)
            · exact hnot ⟨⟨a, ha, by change a.1.val + 1 = shapeH sh; omega, by change a.2.val = shapeW sh; omega⟩,
                ⟨b, hb, by change b.1.val = shapeH sh; omega, by change b.2.val + 1 = shapeW sh; omega⟩⟩
          rcases h_or with h1 | h2
          · refine ⟨(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩), ?_, iff_of_false h1 hu⟩
            rw [adj_iff_l1]; dsimp; omega
          · refine ⟨(⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩), ?_, iff_of_false h2 hu⟩
            rw [adj_iff_l1]; dsimp; omega
      · obtain ⟨q, hadj, hqnot⟩ := unoccupied_good_of_noncorner hn hcard hgint hu hcor
        exact ⟨q, hadj, iff_of_false hqnot hu⟩

private lemma placeCluster_injective {n : ℕ} (hn : 12 ≤ n) :
    Function.Injective (fun p : Σ τ : ClusterClass, ClassDom n τ => placeCluster hn p.1 p.2) := by
  rintro ⟨τ₁, x₁⟩ ⟨τ₂, x₂⟩ heq
  dsimp only at heq
  let sh₁ := classSh τ₁; let sh₂ := classSh τ₂
  let r1 := base1D n (classRM τ₁) (shapeH sh₁) x₁.1
  let c1 := base1D n (classCM τ₁) (shapeW sh₁) x₁.2
  let r2 := base1D n (classRM τ₂) (shapeH sh₂) x₂.1
  let c2 := base1D n (classCM τ₂) (shapeW sh₂) x₂.2
  have hminR : ∀ (τ : ClusterClass) (x : ClassDom n τ),
      (∃ q ∈ placeCluster hn τ x, q.1.val = base1D n (classRM τ) (shapeH (classSh τ)) x.1) ∧
      (∀ q ∈ placeCluster hn τ x, base1D n (classRM τ) (shapeH (classSh τ)) x.1 ≤ q.1.val) := by
    intro τ x
    constructor
    · obtain ⟨p, hp, hp0⟩ := (classSh τ).property.2.2.1
      have h1 : p.1.val ≤ shapeH (classSh τ) := Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.1.val) hp
      have h2 : p.2.val ≤ shapeW (classSh τ) := Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.2.val) hp
      have hb1 := base1D_bounds hn (classRM τ) (shapeH_le_four (classSh τ)) x.1
      have hb2 := base1D_bounds hn (classCM τ) (shapeW_le_four (classSh τ)) x.2
      exact ⟨(⟨base1D n (classRM τ) (shapeH (classSh τ)) x.1 + p.1.val, by omega⟩,
        ⟨base1D n (classCM τ) (shapeW (classSh τ)) x.2 + p.2.val, by omega⟩),
        (mem_placeCluster hn τ x _).mpr ⟨p, hp, rfl, rfl⟩, by dsimp; omega⟩
    · intro q hq
      obtain ⟨p, _, h1, _⟩ := (mem_placeCluster hn τ x q).mp hq
      omega
  have hminC : ∀ (τ : ClusterClass) (x : ClassDom n τ),
      (∃ q ∈ placeCluster hn τ x, q.2.val = base1D n (classCM τ) (shapeW (classSh τ)) x.2) ∧
      (∀ q ∈ placeCluster hn τ x, base1D n (classCM τ) (shapeW (classSh τ)) x.2 ≤ q.2.val) := by
    intro τ x
    constructor
    · obtain ⟨p, hp, hp0⟩ := (classSh τ).property.2.2.2.1
      have h1 : p.1.val ≤ shapeH (classSh τ) := Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.1.val) hp
      have h2 : p.2.val ≤ shapeW (classSh τ) := Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.2.val) hp
      have hb1 := base1D_bounds hn (classRM τ) (shapeH_le_four (classSh τ)) x.1
      have hb2 := base1D_bounds hn (classCM τ) (shapeW_le_four (classSh τ)) x.2
      exact ⟨(⟨base1D n (classRM τ) (shapeH (classSh τ)) x.1 + p.1.val, by omega⟩,
        ⟨base1D n (classCM τ) (shapeW (classSh τ)) x.2 + p.2.val, by omega⟩),
        (mem_placeCluster hn τ x _).mpr ⟨p, hp, rfl, rfl⟩, by dsimp; omega⟩
    · intro q hq
      obtain ⟨p, _, _, h2⟩ := (mem_placeCluster hn τ x q).mp hq
      omega
  have hr12 : r1 = r2 := by
    obtain ⟨⟨q1, hq1, h1⟩, hle1⟩ := hminR τ₁ x₁
    obtain ⟨⟨q2, hq2, h2⟩, hle2⟩ := hminR τ₂ x₂
    have := hle2 q1 (heq ▸ hq1)
    have := hle1 q2 (heq.symm ▸ hq2)
    change base1D n (classRM τ₁) (shapeH (classSh τ₁)) x₁.1 = base1D n (classRM τ₂) (shapeH (classSh τ₂)) x₂.1
    omega
  have hc12 : c1 = c2 := by
    obtain ⟨⟨q1, hq1, h1⟩, hle1⟩ := hminC τ₁ x₁
    obtain ⟨⟨q2, hq2, h2⟩, hle2⟩ := hminC τ₂ x₂
    have := hle2 q1 (heq ▸ hq1)
    have := hle1 q2 (heq.symm ▸ hq2)
    change base1D n (classCM τ₁) (shapeW (classSh τ₁)) x₁.2 = base1D n (classCM τ₂) (shapeW (classSh τ₂)) x₂.2
    omega
  have hsh : sh₁ = sh₂ := by
    apply Subtype.ext
    ext p
    have hmem : ∀ (τ : ClusterClass) (x : ClassDom n τ),
        p ∈ (classSh τ).val ↔
        ∃ q ∈ placeCluster hn τ x,
          q.1.val = base1D n (classRM τ) (shapeH (classSh τ)) x.1 + p.1.val ∧
          q.2.val = base1D n (classCM τ) (shapeW (classSh τ)) x.2 + p.2.val := by
      intro τ x
      constructor
      · intro hp
        have h1 : p.1.val ≤ shapeH (classSh τ) := Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.1.val) hp
        have h2 : p.2.val ≤ shapeW (classSh τ) := Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.2.val) hp
        have hb1 := base1D_bounds hn (classRM τ) (shapeH_le_four (classSh τ)) x.1
        have hb2 := base1D_bounds hn (classCM τ) (shapeW_le_four (classSh τ)) x.2
        exact ⟨(⟨base1D n (classRM τ) (shapeH (classSh τ)) x.1 + p.1.val, by omega⟩,
          ⟨base1D n (classCM τ) (shapeW (classSh τ)) x.2 + p.2.val, by omega⟩),
          (mem_placeCluster hn τ x _).mpr ⟨p, hp, rfl, rfl⟩, rfl, rfl⟩
      · rintro ⟨q, hq, hq1, hq2⟩
        obtain ⟨a, ha, ha1, ha2⟩ := (mem_placeCluster hn τ x q).mp hq
        have : a = p := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        rwa [← this]
    rw [hmem τ₁ x₁, hmem τ₂ x₂, heq]
    change (∃ q ∈ placeCluster hn τ₂ x₂, q.1.val = r1 + p.1.val ∧ q.2.val = c1 + p.2.val) ↔
      (∃ q ∈ placeCluster hn τ₂ x₂, q.1.val = r2 + p.1.val ∧ q.2.val = c2 + p.2.val)
    rw [hr12, hc12]
  have h1D_eq : ∀ {h₁ h₂ : ℕ} (hh₁ : h₁ ≤ 4) (heqh : h₁ = h₂)
      {m₁ m₂ : ZoneMode} {y₁ : dom1D n m₁ h₁} {y₂ : dom1D n m₂ h₂},
      base1D n m₁ h₁ y₁ = base1D n m₂ h₂ y₂ → m₁ = m₂ := by
    rintro h _ hh rfl m₁ m₂ y₁ y₂ hbe
    cases m₁ <;> cases m₂ <;> dsimp [base1D] at hbe <;> try rfl
    all_goals
      try (have := y₁.property; omega)
      try (have := y₂.property; omega)
      try omega
  have hrm : classRM τ₁ = classRM τ₂ :=
    h1D_eq (shapeH_le_four sh₁) (congrArg shapeH hsh) hr12
  have hcm : classCM τ₁ = classCM τ₂ :=
    h1D_eq (shapeW_le_four sh₁) (congrArg shapeW hsh) hc12
  have hτ : τ₁ = τ₂ := by
    apply Subtype.ext
    exact Prod.ext hsh (Prod.ext hrm hcm)
  subst hτ
  congr 1
  have h1D_val : ∀ {h : ℕ} {m : ZoneMode} {y₁ y₂ : dom1D n m h},
      base1D n m h y₁ = base1D n m h y₂ → y₁ = y₂ := by
    intro h m y₁ y₂ hbe
    cases m
    · exact Subsingleton.elim y₁ y₂
    · exact Subsingleton.elim y₁ y₂
    · exact Subsingleton.elim y₁ y₂
    · exact Subtype.ext hbe
    · exact Subsingleton.elim y₁ y₂
    · exact Subsingleton.elim y₁ y₂
    · exact Subsingleton.elim y₁ y₂
  exact Prod.ext (h1D_val hr12) (h1D_val hc12)

private lemma placeCluster_surjective {n : ℕ} (hn : 12 ≤ n) {c : Finset (Pt n)}
    (hv : ValidCluster c) :
    ∃ (τ : ClusterClass) (x : ClassDom n τ), placeCluster hn τ x = c := by
  obtain ⟨uR, huR, hminR⟩ := Finset.exists_min_image c (fun p => p.1.val) hv.1.1
  obtain ⟨uC, huC, hminC⟩ := Finset.exists_min_image c (fun p => p.2.val) hv.1.1
  let r0 := uR.1.val
  let c0 := uC.2.val
  have hsp : ∀ p ∈ c, p.1.val - r0 ≤ 4 ∧ p.2.val - c0 ≤ 4 := by
    intro p hp
    have h1 := l1_le_four_of_valid hv huR hp
    have h2 := l1_le_four_of_valid hv huC hp
    have h3 := hminR p hp
    have h4 := hminC p hp
    omega
  let sh0 : Finset (Fin 5 × Fin 5) := c.attach.image fun p =>
    (⟨p.1.1.val - r0, by have := (hsp p.1 p.2).1; omega⟩,
     ⟨p.1.2.val - c0, by have := (hsp p.1 p.2).2; omega⟩)
  have hmem_sh0 : ∀ a : Fin 5 × Fin 5, a ∈ sh0 ↔
      ∃ p ∈ c, p.1.val = r0 + a.1.val ∧ p.2.val = c0 + a.2.val := by
    intro a
    simp only [sh0, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h1 := hminR p hp; have h2 := hminC p hp
      exact ⟨p, hp, by dsimp; omega, by dsimp; omega⟩
    · rintro ⟨p, hp, h1, h2⟩
      exact ⟨p, hp, Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))⟩
  have hsh0_card : sh0.card = c.card := by
    unfold sh0
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro a b hab
      have h1 := congrArg (fun u : Fin 5 × Fin 5 => u.1.val) hab
      have h2 := congrArg (fun u : Fin 5 × Fin 5 => u.2.val) hab
      dsimp at h1 h2
      have ha1 := hminR a.1 a.2; have ha2 := hminC a.1 a.2
      have hb1 := hminR b.1 b.2; have hb2 := hminC b.1 b.2
      exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  let sh : Shape := ⟨sh0, by
    refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · exact ⟨(⟨0, by omega⟩, ⟨uR.2.val - c0, by have := (hsp uR huR).2; omega⟩),
        (hmem_sh0 _).mpr ⟨uR, huR, by dsimp [r0], by have := hminC uR huR; dsimp; omega⟩⟩
    · rw [hsh0_card]; exact hv.2.1
    · exact ⟨(⟨0, by omega⟩, ⟨uR.2.val - c0, by have := (hsp uR huR).2; omega⟩),
        (hmem_sh0 _).mpr ⟨uR, huR, by dsimp [r0], by have := hminC uR huR; dsimp; omega⟩, rfl⟩
    · exact ⟨(⟨uC.1.val - r0, by have := (hsp uC huC).1; omega⟩, ⟨0, by omega⟩),
        (hmem_sh0 _).mpr ⟨uC, huC, by have := hminR uC huC; dsimp; omega, by dsimp [c0]⟩, rfl⟩
    · exact ⟨(⟨0, by omega⟩, ⟨uR.2.val - c0, by have := (hsp uR huR).2; omega⟩),
        (hmem_sh0 _).mpr ⟨uR, huR, by dsimp [r0], by have := hminC uR huR; dsimp; omega⟩⟩
    · intro d hd hsub hcl
      let d' : Finset (Pt n) := c.filter fun p =>
        ∃ a ∈ d, p.1.val = r0 + a.1.val ∧ p.2.val = c0 + a.2.val
      have hd'ne : d'.Nonempty := by
        obtain ⟨a, ha⟩ := hd
        obtain ⟨p, hp, h1, h2⟩ := (hmem_sh0 a).mp (hsub ha)
        exact ⟨p, Finset.mem_filter.mpr ⟨hp, a, ha, h1, h2⟩⟩
      have hd'eq : d' = c := hv.1.2 d' hd'ne (Finset.filter_subset _ _) (by
        intro p hp q hq hnpq
        obtain ⟨hpc, a, ha, hp1, hp2⟩ := Finset.mem_filter.mp hp
        let b : Fin 5 × Fin 5 := (⟨q.1.val - r0, by have := (hsp q hq).1; omega⟩,
          ⟨q.2.val - c0, by have := (hsp q hq).2; omega⟩)
        have hbm : b ∈ sh0 := (hmem_sh0 b).mpr
          ⟨q, hq, by have := hminR q hq; dsimp [b]; omega, by have := hminC q hq; dsimp [b]; omega⟩
        have hnab : ShapeNear a b := by
          rw [nearP_iff_l1] at hnpq; unfold ShapeNear; have := hminR q hq; have := hminC q hq
          dsimp [b]; omega
        exact Finset.mem_filter.mpr ⟨hq, b, hcl a ha b hbm hnab,
          by have := hminR q hq; dsimp [b]; omega, by have := hminC q hq; dsimp [b]; omega⟩)
      apply Finset.Subset.antisymm hsub
      intro a ha
      obtain ⟨p, hp, hp1, hp2⟩ := (hmem_sh0 a).mp ha
      rw [← hd'eq] at hp
      obtain ⟨_, b, hb, hb1, hb2⟩ := Finset.mem_filter.mp hp
      have : b = a := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      rwa [← this]
    · intro a ha
      obtain ⟨p, hp, hp1, hp2⟩ := (hmem_sh0 a).mp ha
      obtain ⟨q, hadj, hiff⟩ := hv.2.2 p
      have hq : q ∈ c := hiff.mpr hp
      let b : Fin 5 × Fin 5 := (⟨q.1.val - r0, by have := (hsp q hq).1; omega⟩,
        ⟨q.2.val - c0, by have := (hsp q hq).2; omega⟩)
      refine ⟨b, (hmem_sh0 b).mpr ⟨q, hq, by have := hminR q hq; dsimp [b]; omega,
        by have := hminC q hq; dsimp [b]; omega⟩, ?_⟩
      rw [adj_iff_l1] at hadj; unfold ShapeAdj
      have := hminR q hq; have := hminC q hq; dsimp [b]; omega⟩
  -- Determine row mode and col mode from r0, shapeH sh and c0, shapeW sh!
  have hr_ub : r0 + shapeH sh < n := by
    obtain ⟨a, ha, hha⟩ := shapeH_mem sh
    obtain ⟨p, hp, hp1, _⟩ := (hmem_sh0 a).mp ha
    have := p.1.isLt; omega
  have hc_ub : c0 + shapeW sh < n := by
    obtain ⟨a, ha, hwa⟩ := shapeW_mem sh
    obtain ⟨p, hp, _, hp2⟩ := (hmem_sh0 a).mp ha
    have := p.2.isLt; omega
  have mkMode : ∀ (b h : ℕ), h ≤ 4 → b + h < n →
      ∃ (m : ZoneMode) (x : dom1D n m h), base1D n m h x = b := by
    intro b h hh hlt
    by_cases h0 : b = 0
    · exact ⟨.T0, (), h0.symm⟩
    by_cases h1 : b = 1
    · exact ⟨.T1, (), h1.symm⟩
    by_cases h2 : b = 2
    · exact ⟨.T2, (), h2.symm⟩
    by_cases hF : b + h ≤ n - 4
    · exact ⟨.F, ⟨b, by omega, hF⟩, rfl⟩
    by_cases hb2 : b + h = n - 3
    · exact ⟨.B2, (), by dsimp [base1D]; omega⟩
    by_cases hb1 : b + h = n - 2
    · exact ⟨.B1, (), by dsimp [base1D]; omega⟩
    · exact ⟨.B0, (), by dsimp [base1D]; omega⟩
  obtain ⟨rm, xr, hxr⟩ := mkMode r0 (shapeH sh) (shapeH_le_four sh) hr_ub
  obtain ⟨cm, xc, hxc⟩ := mkMode c0 (shapeW sh) (shapeW_le_four sh) hc_ub
  have hcor : cornerOk sh rm cm := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨hrm, hcm⟩
      subst hrm; subst hcm
      have hr0z : r0 = 0 := hxr.symm
      have hc0z : c0 = 0 := hxc.symm
      by_cases h00 : ((0, 0) : Fin 5 × Fin 5) ∈ sh.val
      · exact Or.inl h00
      · right; rintro ⟨h01, h10⟩
        have hnot : (⟨0, by omega⟩, ⟨0, by omega⟩) ∉ c := by
          intro hm; exact h00 ((hmem_sh0 (0, 0)).mpr ⟨_, hm, by change 0 = r0 + 0; omega, by change 0 = c0 + 0; omega⟩)
        obtain ⟨q, hadj, hiff⟩ := hv.2.2 (⟨0, by omega⟩, ⟨0, by omega⟩)
        have hqn : q ∉ c := fun h => hnot (hiff.mp h)
        rw [adj_iff_l1] at hadj; dsimp at hadj
        by_cases hq1 : q.1.val = 0
        · obtain ⟨p, hp, hp1, hp2⟩ := (hmem_sh0 (0, 1)).mp h01
          change p.1.val = r0 + 0 at hp1; change p.2.val = c0 + 1 at hp2
          have : q = p := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          exact hqn (this ▸ hp)
        · obtain ⟨p, hp, hp1, hp2⟩ := (hmem_sh0 (1, 0)).mp h10
          change p.1.val = r0 + 1 at hp1; change p.2.val = c0 + 0 at hp2
          have : q = p := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          exact hqn (this ▸ hp)
    · rintro ⟨hrm, hcm⟩
      subst hrm; subst hcm
      have hr0z : r0 = 0 := hxr.symm
      have hc0b : c0 + shapeW sh = n - 1 := by
        have := shapeW_le_four sh; dsimp [base1D] at hxc; omega
      by_cases h0w : ∃ p ∈ sh.val, p.1.val = 0 ∧ p.2.val = shapeW sh
      · exact Or.inl h0w
      · right; rintro ⟨⟨a, ha, ha1, ha2⟩, ⟨b, hb, hb1, hb2⟩⟩
        have hnot : (⟨0, by omega⟩, ⟨n - 1, by omega⟩) ∉ c := by
          intro hm
          have hmem := (hmem_sh0 (⟨0, by omega⟩, ⟨shapeW sh, by have := shapeW_le_four sh; omega⟩)).mpr
            ⟨_, hm, by dsimp; omega, by dsimp; omega⟩
          exact h0w ⟨_, hmem, rfl, rfl⟩
        obtain ⟨q, hadj, hiff⟩ := hv.2.2 (⟨0, by omega⟩, ⟨n - 1, by omega⟩)
        have hqn : q ∉ c := fun h => hnot (hiff.mp h)
        rw [adj_iff_l1] at hadj; dsimp at hadj
        have hq2lt := q.2.isLt
        by_cases hq1 : q.1.val = 0
        · obtain ⟨p, hp, hp1, hp2⟩ := (hmem_sh0 b).mp hb
          have : q = p := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          exact hqn (this ▸ hp)
        · obtain ⟨p, hp, hp1, hp2⟩ := (hmem_sh0 a).mp ha
          have : q = p := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          exact hqn (this ▸ hp)
    · rintro ⟨hrm, hcm⟩
      subst hrm; subst hcm
      have hc0z : c0 = 0 := hxc.symm
      have hr0b : r0 + shapeH sh = n - 1 := by
        have := shapeH_le_four sh; dsimp [base1D] at hxr; omega
      by_cases hh0 : ∃ p ∈ sh.val, p.1.val = shapeH sh ∧ p.2.val = 0
      · exact Or.inl hh0
      · right; rintro ⟨⟨a, ha, ha1, ha2⟩, ⟨b, hb, hb1, hb2⟩⟩
        have hnot : (⟨n - 1, by omega⟩, ⟨0, by omega⟩) ∉ c := by
          intro hm
          have hmem := (hmem_sh0 (⟨shapeH sh, by have := shapeH_le_four sh; omega⟩, ⟨0, by omega⟩)).mpr
            ⟨_, hm, by dsimp; omega, by dsimp; omega⟩
          exact hh0 ⟨_, hmem, rfl, rfl⟩
        obtain ⟨q, hadj, hiff⟩ := hv.2.2 (⟨n - 1, by omega⟩, ⟨0, by omega⟩)
        have hqn : q ∉ c := fun h => hnot (hiff.mp h)
        rw [adj_iff_l1] at hadj; dsimp at hadj
        have hq1lt := q.1.isLt
        by_cases hq2 : q.2.val = 0
        · obtain ⟨p, hp, hp1, hp2⟩ := (hmem_sh0 b).mp hb
          have : q = p := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          exact hqn (this ▸ hp)
        · obtain ⟨p, hp, hp1, hp2⟩ := (hmem_sh0 a).mp ha
          have : q = p := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          exact hqn (this ▸ hp)
    · rintro ⟨hrm, hcm⟩
      subst hrm; subst hcm
      have hr0b : r0 + shapeH sh = n - 1 := by
        have := shapeH_le_four sh; dsimp [base1D] at hxr; omega
      have hc0b : c0 + shapeW sh = n - 1 := by
        have := shapeW_le_four sh; dsimp [base1D] at hxc; omega
      by_cases hhw : ∃ p ∈ sh.val, p.1.val = shapeH sh ∧ p.2.val = shapeW sh
      · exact Or.inl hhw
      · right; rintro ⟨⟨a, ha, ha1, ha2⟩, ⟨b, hb, hb1, hb2⟩⟩
        have hnot : (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) ∉ c := by
          intro hm
          have hmem := (hmem_sh0 (⟨shapeH sh, by have := shapeH_le_four sh; omega⟩,
            ⟨shapeW sh, by have := shapeW_le_four sh; omega⟩)).mpr ⟨_, hm, by dsimp; omega, by dsimp; omega⟩
          exact hhw ⟨_, hmem, rfl, rfl⟩
        obtain ⟨q, hadj, hiff⟩ := hv.2.2 (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩)
        have hqn : q ∉ c := fun h => hnot (hiff.mp h)
        rw [adj_iff_l1] at hadj; dsimp at hadj
        have hq1lt := q.1.isLt; have hq2lt := q.2.isLt
        by_cases hq1 : q.1.val = n - 1
        · obtain ⟨p, hp, hp1, hp2⟩ := (hmem_sh0 b).mp hb
          have : q = p := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          exact hqn (this ▸ hp)
        · obtain ⟨p, hp, hp1, hp2⟩ := (hmem_sh0 a).mp ha
          have : q = p := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          exact hqn (this ▸ hp)
  refine ⟨⟨(sh, rm, cm), hcor⟩, (xr, xc), ?_⟩
  ext q
  rw [mem_placeCluster]
  change (∃ a ∈ sh0, q.1.val = base1D n rm (shapeH sh) xr + a.1.val ∧
    q.2.val = base1D n cm (shapeW sh) xc + a.2.val) ↔ q ∈ c
  rw [hxr, hxc]
  constructor
  · rintro ⟨a, ha, hq1, hq2⟩
    obtain ⟨p, hp, hp1, hp2⟩ := (hmem_sh0 a).mp ha
    have : p = q := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    rwa [← this]
  · intro hq
    let a : Fin 5 × Fin 5 := (⟨q.1.val - r0, by have := (hsp q hq).1; omega⟩,
      ⟨q.2.val - c0, by have := (hsp q hq).2; omega⟩)
    have h1 := hminR q hq; have h2 := hminC q hq
    exact ⟨a, (hmem_sh0 a).mpr ⟨q, hq, by dsimp [a]; omega, by dsimp [a]; omega⟩,
      by dsimp [a]; omega, by dsimp [a]; omega⟩

/-! ### Part 4: Ordered-Tuple Reduction and Inclusion-Exclusion -/

private def AdmissibleP (n : ℕ) (F : Finset (Finset (Pt n))) : Prop :=
  (∀ c ∈ F, ValidCluster c) ∧
  (∀ c ∈ F, ∀ d ∈ F, ClustersNear c d → c = d) ∧
  (∀ r ≤ 3, ∀ t ≤ 3, (∑ c ∈ F, (c ∩ winP n r t).card) = 4)

private lemma admissible_card_bounds {n : ℕ} (hn : 12 ≤ n) {F : Finset (Finset (Pt n))}
    (hF : AdmissibleP n F) : 1 ≤ F.card ∧ F.card ≤ 8 := by
  constructor
  · by_contra h0
    have hFe : F = ∅ := Finset.card_eq_zero.mp (by omega)
    have h4 := hF.2.2 0 (by decide) 0 (by decide)
    rw [hFe] at h4; simp at h4
  · have hcov : ∀ c ∈ F, 2 ≤ (c ∩ winP n 0 0).card + (c ∩ winP n 0 3).card +
        (c ∩ winP n 3 0).card + (c ∩ winP n 3 3).card := by
      intro c hc
      have hge2 := card_ge_two_of_good (hF.1 c hc).1.1 (hF.1 c hc).2.2
      have hsub : c ⊆ (c ∩ winP n 0 0) ∪ (c ∩ winP n 0 3) ∪ (c ∩ winP n 3 0) ∪ (c ∩ winP n 3 3) := by
        intro p hp
        have h1 := p.1.isLt; have h2 := p.2.isLt
        by_cases hr : p.1.val < n - 3 <;> by_cases hc' : p.2.val < n - 3
        · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left
          exact Finset.mem_inter.mpr ⟨hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega, by omega, by omega⟩⟩
        · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
          exact Finset.mem_inter.mpr ⟨hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega, by omega, by omega⟩⟩
        · apply Finset.mem_union_left; apply Finset.mem_union_right
          exact Finset.mem_inter.mpr ⟨hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega, by omega, by omega⟩⟩
        · apply Finset.mem_union_right
          exact Finset.mem_inter.mpr ⟨hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega, by omega, by omega⟩⟩
      have hle := Finset.card_le_card hsub
      have u1 := Finset.card_union_le ((c ∩ winP n 0 0) ∪ (c ∩ winP n 0 3) ∪ (c ∩ winP n 3 0)) (c ∩ winP n 3 3)
      have u2 := Finset.card_union_le ((c ∩ winP n 0 0) ∪ (c ∩ winP n 0 3)) (c ∩ winP n 3 0)
      have u3 := Finset.card_union_le (c ∩ winP n 0 0) (c ∩ winP n 0 3)
      omega
    have hsum := Finset.sum_le_sum hcov
    simp only [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib] at hsum
    rw [hF.2.2 0 (by decide) 0 (by decide), hF.2.2 0 (by decide) 3 (by decide),
      hF.2.2 3 (by decide) 0 (by decide), hF.2.2 3 (by decide) 3 (by decide)] at hsum
    omega

private abbrev GoodTuples (k : ℕ) :=
  {τ : Fin k → ClusterClass // ∀ r t : Fin 4, (∑ a : Fin k, weightMat (τ a) r t) = 4}

private lemma goodTuples_dof_le_four {k : ℕ} (τ : GoodTuples k) :
    (∑ a : Fin k, classDof (τ.val a)) ≤ 4 := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun a _ => dof_weight_bound (τ.val a)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    τ.property 0 0, τ.property 0 3, τ.property 3 0, τ.property 3 3] at hsum
  omega

private abbrev TupleDom (n : ℕ) {k : ℕ} (τ : Fin k → ClusterClass) :=
  ∀ a : Fin k, ClassDom n (τ a)

private abbrev SepTuple {n : ℕ} (hn : 12 ≤ n) {k : ℕ} (τ : Fin k → ClusterClass) :=
  {x : TupleDom n τ // ∀ a b : Fin k, a ≠ b →
    ¬ ClustersNear (placeCluster hn (τ a) (x a)) (placeCluster hn (τ b) (x b))}

private abbrev ConflictTuple {n : ℕ} (hn : 12 ≤ n) {k : ℕ} (τ : Fin k → ClusterClass)
    (G : SimpleGraph (Fin k)) :=
  {x : TupleDom n τ // ∀ a b : Fin k, G.Adj a b →
    ClustersNear (placeCluster hn (τ a) (x a)) (placeCluster hn (τ b) (x b))}

private lemma card_eq_zero_of_isEmpty {α : Type*} [h : IsEmpty α] : Nat.card α = 0 :=
  Nat.card_eq_zero.mpr (Or.inl h)

private lemma card_admissible_eq_sum {n : ℕ} (hn : 12 ≤ n) :
    ((Nat.card {F : Finset (Finset (Pt n)) // AdmissibleP n F} : ℕ) : ℚ) =
      ∑ k ∈ Finset.Icc 1 8, (1 / (k.factorial : ℚ)) *
        ∑ τ : GoodTuples k, (Nat.card (SepTuple hn τ.val) : ℚ) := by
  classical
  -- Partition {F // AdmissibleP n F} by F.card ∈ Icc 1 8
  let Adm := {F : Finset (Finset (Pt n)) // AdmissibleP n F}
  let AdmK (k : ℕ) := {F : Adm // F.val.card = k}
  have hpart : Nat.card Adm = ∑ k ∈ Finset.Icc 1 8, Nat.card (AdmK k) := by
    have heq : Adm ≃ Σ k : Finset.Icc 1 8, AdmK k.val :=
      { toFun := fun F => ⟨⟨F.val.card, Finset.mem_Icc.mpr (admissible_card_bounds hn F.property)⟩, ⟨F, rfl⟩⟩
        invFun := fun ⟨_, F⟩ => F.val
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨k, hk⟩, ⟨F, hFk⟩⟩ => by cases hFk; rfl }
    rw [Nat.card_congr heq, Nat.card_sigma, Finset.sum_coe_sort (Finset.Icc 1 8) (fun k => Nat.card (AdmK k))]
  rw [hpart, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hfac_ne : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  -- Show k! * Nat.card (AdmK k) = ∑ τ : GoodTuples k, Nat.card (SepTuple hn τ.val)
  suffices hcount : k.factorial * Nat.card (AdmK k) =
      ∑ τ : GoodTuples k, Nat.card (SepTuple hn τ.val) by
    have hq : (k.factorial : ℚ) * (Nat.card (AdmK k) : ℚ) =
        ∑ τ : GoodTuples k, (Nat.card (SepTuple hn τ.val) : ℚ) := by
      exact_mod_cast hcount
    rw [one_div, ← hq, inv_mul_cancel_left₀ hfac_ne]
  -- Bijection between (Σ F : AdmK k, Fin k ≃ F.val.val) and (Σ τ : GoodTuples k, SepTuple hn τ.val)
  let LHS := Σ F : AdmK k, (Fin k ≃ F.val.val)
  let RHS := Σ τ : GoodTuples k, SepTuple hn τ.val
  have hcard_L : Nat.card LHS = k.factorial * Nat.card (AdmK k) := by
    rw [Nat.card_sigma]
    have hfib : ∀ F : AdmK k, Nat.card (Fin k ≃ F.val.val) = k.factorial := by
      intro F
      rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [F.property]))]
      simp [Fintype.card_perm]
    simp_rw [hfib]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, ← Nat.card_eq_fintype_card]
  have hcard_R : Nat.card RHS = ∑ τ : GoodTuples k, Nat.card (SepTuple hn τ.val) := by
    rw [Nat.card_sigma]
  rw [← hcard_L, ← hcard_R]
  -- Construct the bijection LHS ≃ RHS using placeCluster_injective and placeCluster_surjective!
  have hbij : Function.Bijective (fun p : RHS =>
      let F0 : Finset (Finset (Pt n)) := Finset.univ.image (fun a => placeCluster hn (p.1.val a) (p.2.val a))
      have hinj : Function.Injective (fun a => placeCluster hn (p.1.val a) (p.2.val a)) := by
        intro a b hab
        by_contra hne
        have hself : ClustersNear (placeCluster hn (p.1.val a) (p.2.val a))
            (placeCluster hn (p.1.val a) (p.2.val a)) := by
          obtain ⟨q, hq⟩ := (placeCluster_valid hn (p.1.val a) (p.2.val a)).1.1
          exact ⟨q, hq, q, hq, nearP_refl q⟩
        have hnear : ClustersNear (placeCluster hn (p.1.val a) (p.2.val a))
            (placeCluster hn (p.1.val b) (p.2.val b)) := by dsimp only at hab; rw [← hab]; exact hself
        exact p.2.property a b hne hnear
      have hAdm : AdmissibleP n F0 := by
        refine ⟨?_, ?_, ?_⟩
        · intro c hc
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hc
          exact placeCluster_valid hn _ _
        · intro c hc d hd hnear
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hc
          obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hd
          by_cases hab : a = b
          · subst hab; rfl
          · exact absurd hnear (p.2.property a b hab)
        · intro r hr t ht
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          have hwt : ∀ a : Fin k, (placeCluster hn (p.1.val a) (p.2.val a) ∩ winP n r t).card =
              weightMat (p.1.val a) ⟨r, by omega⟩ ⟨t, by omega⟩ :=
            fun a => placeCluster_weight hn (p.1.val a) (p.2.val a) ⟨r, by omega⟩ ⟨t, by omega⟩
          simp_rw [hwt]
          exact p.1.property ⟨r, by omega⟩ ⟨t, by omega⟩
      have hFcard : F0.card = k := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      (⟨⟨⟨F0, hAdm⟩, hFcard⟩, Equiv.ofBijective
        (fun a => ⟨placeCluster hn (p.1.val a) (p.2.val a), Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩)
        ⟨fun a b h => hinj (congrArg Subtype.val h),
         fun ⟨c, hc⟩ => by obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hc; exact ⟨a, rfl⟩⟩⟩ : LHS)) := by
    constructor
    · rintro ⟨τ₁, x₁⟩ ⟨τ₂, x₂⟩ heq
      have hfun : ∀ a : Fin k, placeCluster hn (τ₁.val a) (x₁.val a) =
          placeCluster hn (τ₂.val a) (x₂.val a) := by
        intro a
        have := congrArg (fun u : LHS => (u.2 a).val) heq
        exact this
      have hpair : ∀ a : Fin k, (⟨τ₁.val a, x₁.val a⟩ : Σ τ : ClusterClass, ClassDom n τ) =
          ⟨τ₂.val a, x₂.val a⟩ := fun a => placeCluster_injective hn (hfun a)
      have hτ : τ₁ = τ₂ := Subtype.ext (funext fun a => congrArg Sigma.fst (hpair a))
      subst hτ
      congr 1
      apply Subtype.ext
      funext a
      exact eq_of_heq (Sigma.mk.inj_iff.mp (hpair a)).2
    · rintro ⟨⟨⟨F, hAdm⟩, hFcard⟩, e⟩
      choose τ0 x0 hpl using fun a : Fin k => placeCluster_surjective hn (hAdm.1 (e a).val (e a).property)
      have hgood : ∀ r t : Fin 4, (∑ a : Fin k, weightMat (τ0 a) r t) = 4 := by
        intro r t
        have hwt : ∀ a : Fin k, weightMat (τ0 a) r t = ((e a).val ∩ winP n r.val t.val).card := by
          intro a; rw [← hpl a, placeCluster_weight]
        simp_rw [hwt]
        rw [Equiv.sum_comp e (fun c : F => (c.val ∩ winP n r.val t.val).card)]
        rw [Finset.sum_coe_sort F (fun c => (c ∩ winP n r.val t.val).card)]
        exact hAdm.2.2 r.val (by omega) t.val (by omega)
      have hsep : ∀ a b : Fin k, a ≠ b →
          ¬ ClustersNear (placeCluster hn (τ0 a) (x0 a)) (placeCluster hn (τ0 b) (x0 b)) := by
        intro a b hab hnear
        rw [hpl a, hpl b] at hnear
        have heq := hAdm.2.1 (e a).val (e a).property (e b).val (e b).property hnear
        exact hab (e.injective (Subtype.ext heq))
      refine ⟨⟨⟨τ0, hgood⟩, ⟨x0, hsep⟩⟩, ?_⟩
      have hF0 : Finset.univ.image (fun a => placeCluster hn (τ0 a) (x0 a)) = F := by
        ext c
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, rfl⟩; rw [hpl a]; exact (e a).property
        · intro hc; exact ⟨e.symm ⟨c, hc⟩, by rw [hpl]; simp⟩
      have hsigma_eq : ∀ {F₁ F₂ : AdmK k} (hF : F₁.val.val = F₂.val.val)
          {e₁ : Fin k ≃ F₁.val.val} {e₂ : Fin k ≃ F₂.val.val}
          (he : ∀ a, (e₁ a).val = (e₂ a).val), (⟨F₁, e₁⟩ : LHS) = ⟨F₂, e₂⟩ := by
        rintro ⟨⟨F₁, hA₁⟩, hc₁⟩ ⟨⟨F₂, hA₂⟩, hc₂⟩ hF e₁ e₂ he
        dsimp at hF; subst hF
        congr 1; apply Equiv.ext; intro a; exact Subtype.ext (he a)
      exact hsigma_eq hF0 (fun a => hpl a)
  exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm

private def mkGraphOfEdges {k : ℕ} (E : Finset (Sym2 (Fin k))) : SimpleGraph (Fin k) where
  Adj a b := a ≠ b ∧ s(a, b) ∈ E
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma card_sepTuple_eq_IE {n : ℕ} (hn : 12 ≤ n) {k : ℕ} (τ : Fin k → ClusterClass) :
    (Nat.card (SepTuple hn τ) : ℚ) =
      ∑ G : SimpleGraph (Fin k),
        (-1 : ℚ) ^ G.edgeFinset.card * (Nat.card (ConflictTuple hn τ G) : ℚ) := by
  classical
  -- Rewrite Nat.card as sum of indicators over x : TupleDom n τ!
  have hL : (Nat.card (SepTuple hn τ) : ℚ) =
      ∑ x : TupleDom n τ,
        if ∀ a b : Fin k, a ≠ b →
          ¬ ClustersNear (placeCluster hn (τ a) (x a)) (placeCluster hn (τ b) (x b))
        then (1 : ℚ) else 0 := by
    unfold SepTuple
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro x _; split_ifs <;> simp
  have hR : ∀ G : SimpleGraph (Fin k), (Nat.card (ConflictTuple hn τ G) : ℚ) =
      ∑ x : TupleDom n τ,
        if ∀ a b : Fin k, G.Adj a b →
          ClustersNear (placeCluster hn (τ a) (x a)) (placeCluster hn (τ b) (x b))
        then (1 : ℚ) else 0 := by
    intro G
    unfold ConflictTuple
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro x _; split_ifs <;> simp
  rw [hL]
  simp_rw [hR, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  -- Define the conflict graph Hx of x!
  let Hx : SimpleGraph (Fin k) :=
    { Adj := fun a b => a ≠ b ∧ ClustersNear (placeCluster hn (τ a) (x a)) (placeCluster hn (τ b) (x b))
      symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨p, hp, q, hq, hnpq⟩ := h.2; ⟨q, hq, p, hp, nearP_symm hnpq⟩⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hsub_iff : ∀ G : SimpleGraph (Fin k),
      (∀ a b : Fin k, G.Adj a b →
        ClustersNear (placeCluster hn (τ a) (x a)) (placeCluster hn (τ b) (x b))) ↔
      G.edgeFinset ⊆ Hx.edgeFinset := by
    intro G
    constructor
    · intro h e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset] at he ⊢
        exact ⟨G.ne_of_adj he, h a b he⟩
    · intro h a b hab
      have he : s(a, b) ∈ Hx.edgeFinset := h (SimpleGraph.mem_edgeFinset.mpr hab)
      exact (SimpleGraph.mem_edgeFinset.mp he).2
  have hsep_iff : (∀ a b : Fin k, a ≠ b →
      ¬ ClustersNear (placeCluster hn (τ a) (x a)) (placeCluster hn (τ b) (x b))) ↔
      Hx.edgeFinset = ∅ := by
    constructor
    · intro h
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj := SimpleGraph.mem_edgeFinset.mp he
        exact h a b hadj.1 hadj.2
    · intro h a b hab hnear
      have he : s(a, b) ∈ Hx.edgeFinset := SimpleGraph.mem_edgeFinset.mpr ⟨hab, hnear⟩
      rw [h] at he; exact Finset.notMem_empty _ he
  -- Convert sum over SimpleGraph (Fin k) with G.edgeFinset ⊆ Hx.edgeFinset to sum over powerset Hx.edgeFinset!
  have hsum_eq : (∑ G : SimpleGraph (Fin k),
      (-1 : ℚ) ^ G.edgeFinset.card *
        (if ∀ a b : Fin k, G.Adj a b →
          ClustersNear (placeCluster hn (τ a) (x a)) (placeCluster hn (τ b) (x b))
         then (1 : ℚ) else 0)) =
      ∑ E ∈ Hx.edgeFinset.powerset, (-1 : ℚ) ^ E.card := by
    simp_rw [hsub_iff, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    refine Finset.sum_bij (fun G _ => G.edgeFinset) ?_ ?_ ?_ ?_
    · intro G hG
      exact Finset.mem_powerset.mpr (Finset.mem_filter.mp hG).2
    · intro G₁ _ G₂ _ hE
      ext a b
      have := Finset.ext_iff.mp hE s(a, b)
      simpa [SimpleGraph.mem_edgeFinset] using this
    · intro E hE
      have hEsub := Finset.mem_powerset.mp hE
      have hGE : (mkGraphOfEdges E).edgeFinset = E := by
        ext e
        revert e
        refine Sym2.ind fun a b => ?_
        rw [SimpleGraph.mem_edgeFinset]
        change (a ≠ b ∧ s(a, b) ∈ E) ↔ s(a, b) ∈ E
        constructor
        · exact And.right
        · intro hm
          have hne : a ≠ b := (SimpleGraph.mem_edgeFinset.mp (hEsub hm)).1
          exact ⟨hne, hm⟩
      refine ⟨mkGraphOfEdges E, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro e he
        have he' : e ∈ (mkGraphOfEdges E).edgeFinset := by convert he
        rw [hGE] at he'
        exact hEsub he'
      · convert hGE
    · intro G _; rfl
  rw [hsum_eq]
  simp only [hsep_iff]
  by_cases hE : Hx.edgeFinset = ∅
  · rw [hE]; simp
  · rw [if_neg hE]
    have hbin : ∑ E ∈ Hx.edgeFinset.powerset, (-1 : ℚ) ^ E.card =
        ((-1 : ℚ) + 1) ^ Hx.edgeFinset.card := by
      have h1 : ∑ E ∈ Hx.edgeFinset.powerset, (-1 : ℚ) ^ E.card =
          ∑ E ∈ Hx.edgeFinset.powerset,
            (∏ _e ∈ E, (-1 : ℚ)) * (∏ _e ∈ Hx.edgeFinset \ E, (1 : ℚ)) := by
        apply Finset.sum_congr rfl; intro E _; simp
      rw [h1, ← Finset.prod_add (s := Hx.edgeFinset) (f := fun _ => (-1 : ℚ)) (g := fun _ => (1 : ℚ))]
      rw [Finset.prod_const]
    rw [hbin, neg_add_cancel, zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hE))]

/-! ### Part 5: Isolated Vertices, Colliding Domino Pairs, and Degree-4 Polynomiality -/

private lemma card_dom1D_isPolyLe (m : ZoneMode) {h : ℕ} (hh : h ≤ 4) :
    IsPolyLe (dof1D m) (fun n => (Nat.card (dom1D n m h) : ℚ)) := by
  cases m with
  | F =>
    have hcard : ∀ n, 12 ≤ n → (Nat.card (dom1D n .F h) : ℚ) = 1 * (n : ℚ) + (-(6 + h : ℕ) : ℚ) := by
      intro n hn
      have heq : dom1D n .F h ≃ Fin (n - 6 - h) :=
        { toFun := fun ⟨x, hx⟩ => ⟨x - 3, by omega⟩
          invFun := fun i => ⟨i.val + 3, by have := i.isLt; omega, by have := i.isLt; omega⟩
          left_inv := fun ⟨x, hx⟩ => Subtype.ext (by dsimp; omega)
          right_inv := fun i => Fin.ext (by dsimp; omega) }
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fin]
      have : (n - 6 - h : ℕ) + (6 + h) = n := by omega
      have hq : ((n - 6 - h : ℕ) : ℚ) + ((6 + h : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast this
      linarith
    exact isPolyLe_congr (fun n hn => (hcard n hn).symm) (isPolyLe_linear 1 (-(6 + h : ℕ) : ℚ))
  | _ =>
    refine isPolyLe_congr (fun n _ => ?_) (isPolyLe_const 1)
    change (1 : ℚ) = (Nat.card Unit : ℚ)
    simp

private lemma card_classDom_isPolyLe (τ : ClusterClass) :
    IsPolyLe (classDof τ) (fun n => (Nat.card (ClassDom n τ) : ℚ)) := by
  have hprod : ∀ n, 12 ≤ n → (Nat.card (ClassDom n τ) : ℚ) =
      (Nat.card (dom1D n (classRM τ) (shapeH (classSh τ))) : ℚ) *
      (Nat.card (dom1D n (classCM τ) (shapeW (classSh τ))) : ℚ) := by
    intro n _
    rw [Nat.card_prod, Nat.cast_mul]
  exact isPolyLe_congr (fun n hn => (hprod n hn).symm)
    (isPolyLe_mul (card_dom1D_isPolyLe (classRM τ) (shapeH_le_four (classSh τ)))
                  (card_dom1D_isPolyLe (classCM τ) (shapeW_le_four (classSh τ))))

private lemma card_pair1D_isPolyLe (m₁ m₂ : ZoneMode) {h₁ h₂ : ℕ}
    (hh₁ : h₁ ≤ 1) (hh₂ : h₂ ≤ 1) (dr : ℤ) (hdr : -3 ≤ dr ∧ dr ≤ 3) :
    IsPolyLe (dof1D m₁ + dof1D m₂) (fun n =>
      (Nat.card {p : dom1D n m₁ h₁ × dom1D n m₂ h₂ //
        (base1D n m₂ h₂ p.2 : ℤ) - (base1D n m₁ h₁ p.1 : ℤ) = dr} : ℚ)) := by
  -- Helper for subsingleton-type 1D counts (0 or 1, constant in n ≥ 12)
  have hconst_iff : ∀ (P : Prop) [Decidable P],
      (∀ n, 12 ≤ n →
        Nat.card {p : dom1D n m₁ h₁ × dom1D n m₂ h₂ //
          (base1D n m₂ h₂ p.2 : ℤ) - (base1D n m₁ h₁ p.1 : ℤ) = dr} = if P then 1 else 0) →
      IsPolyLe (dof1D m₁ + dof1D m₂) (fun n =>
        (Nat.card {p : dom1D n m₁ h₁ × dom1D n m₂ h₂ //
          (base1D n m₂ h₂ p.2 : ℤ) - (base1D n m₁ h₁ p.1 : ℤ) = dr} : ℚ)) := by
    intro P _ h
    refine isPolyLe_mono (Nat.zero_le _) (isPolyLe_congr (fun n hn => ?_) (isPolyLe_const (if P then 1 else 0)))
    rw [h n hn]; split_ifs <;> simp
  have hunit_unit : ∀ (c : ℤ),
      (∀ n, 12 ≤ n → ∀ p : dom1D n m₁ h₁ × dom1D n m₂ h₂,
        (base1D n m₂ h₂ p.2 : ℤ) - (base1D n m₁ h₁ p.1 : ℤ) = c) →
      Subsingleton (dom1D 12 m₁ h₁) → Subsingleton (dom1D 12 m₂ h₂) →
      (∀ n, Nonempty (dom1D n m₁ h₁) ∧ Subsingleton (dom1D n m₁ h₁) ∧
            Nonempty (dom1D n m₂ h₂) ∧ Subsingleton (dom1D n m₂ h₂)) →
      IsPolyLe (dof1D m₁ + dof1D m₂) (fun n =>
        (Nat.card {p : dom1D n m₁ h₁ × dom1D n m₂ h₂ //
          (base1D n m₂ h₂ p.2 : ℤ) - (base1D n m₁ h₁ p.1 : ℤ) = dr} : ℚ)) := by
    intro c hc _ _ hall
    apply hconst_iff (c = dr)
    intro n hn
    obtain ⟨⟨a⟩, hs1, ⟨b⟩, hs2⟩ := hall n
    by_cases he : c = dr
    · rw [if_pos he]
      rw [Nat.card_eq_one_iff_exists]
      refine ⟨⟨(a, b), by rw [hc n hn]; exact he⟩, fun ⟨⟨a', b'⟩, _⟩ => ?_⟩
      exact Subtype.ext (Prod.ext (Subsingleton.elim a' a) (Subsingleton.elim b' b))
    · rw [if_neg he]
      exact @card_eq_zero_of_isEmpty _ ⟨fun ⟨p, hp⟩ => he ((hc n hn p).symm.trans hp)⟩
  have hzero : (∀ n, 12 ≤ n → ∀ p : dom1D n m₁ h₁ × dom1D n m₂ h₂,
      (base1D n m₂ h₂ p.2 : ℤ) - (base1D n m₁ h₁ p.1 : ℤ) ≠ dr) →
      IsPolyLe (dof1D m₁ + dof1D m₂) (fun n =>
        (Nat.card {p : dom1D n m₁ h₁ × dom1D n m₂ h₂ //
          (base1D n m₂ h₂ p.2 : ℤ) - (base1D n m₁ h₁ p.1 : ℤ) = dr} : ℚ)) := by
    intro hne
    apply hconst_iff False
    intro n hn
    rw [if_neg not_false]
    exact @card_eq_zero_of_isEmpty _ ⟨fun ⟨p, hp⟩ => hne n hn p hp⟩
  cases m₁ <;> cases m₂
  -- T x T (9 cases)
  · exact hunit_unit 0 (fun _ _ _ => by simp [base1D]) inferInstance inferInstance (fun _ => ⟨⟨()⟩, inferInstance, ⟨()⟩, inferInstance⟩)
  · exact hunit_unit 1 (fun _ _ _ => by simp [base1D]) inferInstance inferInstance (fun _ => ⟨⟨()⟩, inferInstance, ⟨()⟩, inferInstance⟩)
  · exact hunit_unit 2 (fun _ _ _ => by simp [base1D]) inferInstance inferInstance (fun _ => ⟨⟨()⟩, inferInstance, ⟨()⟩, inferInstance⟩)
  -- T0 x F
  · apply hconst_iff (3 ≤ dr)
    intro n hn
    by_cases h3 : 3 ≤ dr
    · rw [if_pos h3, Nat.card_eq_one_iff_exists]
      refine ⟨⟨((), ⟨dr.toNat, by omega, by omega⟩), by dsimp [base1D]; omega⟩, fun ⟨⟨u, y⟩, hy⟩ => ?_⟩
      exact Subtype.ext (Prod.ext (Subsingleton.elim u ()) (Subtype.ext (by dsimp [base1D] at hy; dsimp; omega)))
    · rw [if_neg h3]
      exact @card_eq_zero_of_isEmpty _ ⟨fun ⟨⟨_, y⟩, hy⟩ => by have := y.property; dsimp [base1D] at hy; omega⟩
  -- T0 x B (3 cases: gap >= 6 > 3)
  · exact hzero (fun n hn _ => by dsimp [base1D]; omega)
  · exact hzero (fun n hn _ => by dsimp [base1D]; omega)
  · exact hzero (fun n hn _ => by dsimp [base1D]; omega)
  -- T1 x ...
  · exact hunit_unit (-1) (fun _ _ _ => by simp [base1D]) inferInstance inferInstance (fun _ => ⟨⟨()⟩, inferInstance, ⟨()⟩, inferInstance⟩)
  · exact hunit_unit 0 (fun _ _ _ => by simp [base1D]) inferInstance inferInstance (fun _ => ⟨⟨()⟩, inferInstance, ⟨()⟩, inferInstance⟩)
  · exact hunit_unit 1 (fun _ _ _ => by simp [base1D]) inferInstance inferInstance (fun _ => ⟨⟨()⟩, inferInstance, ⟨()⟩, inferInstance⟩)
  -- T1 x F
  · apply hconst_iff (2 ≤ dr)
    intro n hn
    by_cases h2 : 2 ≤ dr
    · rw [if_pos h2, Nat.card_eq_one_iff_exists]
      refine ⟨⟨((), ⟨(1 + dr).toNat, by omega, by omega⟩), by dsimp [base1D]; omega⟩, fun ⟨⟨u, y⟩, hy⟩ => ?_⟩
      exact Subtype.ext (Prod.ext (Subsingleton.elim u ()) (Subtype.ext (by dsimp [base1D] at hy; dsimp; omega)))
    · rw [if_neg h2]
      exact @card_eq_zero_of_isEmpty _ ⟨fun ⟨⟨_, y⟩, hy⟩ => by have := y.property; dsimp [base1D] at hy; omega⟩
  -- T1 x B
  · exact hzero (fun n hn _ => by dsimp [base1D]; omega)
  · exact hzero (fun n hn _ => by dsimp [base1D]; omega)
  · exact hzero (fun n hn _ => by dsimp [base1D]; omega)
  -- T2 x ...
  · exact hunit_unit (-2) (fun _ _ _ => by simp [base1D]) inferInstance inferInstance (fun _ => ⟨⟨()⟩, inferInstance, ⟨()⟩, inferInstance⟩)
  · exact hunit_unit (-1) (fun _ _ _ => by simp [base1D]) inferInstance inferInstance (fun _ => ⟨⟨()⟩, inferInstance, ⟨()⟩, inferInstance⟩)
  · exact hunit_unit 0 (fun _ _ _ => by simp [base1D]) inferInstance inferInstance (fun _ => ⟨⟨()⟩, inferInstance, ⟨()⟩, inferInstance⟩)
  -- T2 x F
  · apply hconst_iff (1 ≤ dr)
    intro n hn
    by_cases h1 : 1 ≤ dr
    · rw [if_pos h1, Nat.card_eq_one_iff_exists]
      refine ⟨⟨((), ⟨(2 + dr).toNat, by omega, by omega⟩), by dsimp [base1D]; omega⟩, fun ⟨⟨u, y⟩, hy⟩ => ?_⟩
      exact Subtype.ext (Prod.ext (Subsingleton.elim u ()) (Subtype.ext (by dsimp [base1D] at hy; dsimp; omega)))
    · rw [if_neg h1]
      exact @card_eq_zero_of_isEmpty _ ⟨fun ⟨⟨_, y⟩, hy⟩ => by have := y.property; dsimp [base1D] at hy; omega⟩
  -- T2 x B
  · exact hzero (fun n hn _ => by dsimp [base1D]; omega)
  · exact hzero (fun n hn _ => by dsimp [base1D]; omega)
  · exact hzero (fun n hn _ => by dsimp [base1D]; omega)
  -- F x T0, T1, T2
  · apply hconst_iff (dr ≤ -3)
    intro n hn
    by_cases h : dr ≤ -3
    · rw [if_pos h, Nat.card_eq_one_iff_exists]
      refine ⟨⟨(⟨(-dr).toNat, by omega, by omega⟩, ()), by dsimp [base1D]; omega⟩, fun ⟨⟨y, u⟩, hy⟩ => ?_⟩
      exact Subtype.ext (Prod.ext (Subtype.ext (by dsimp [base1D] at hy; dsimp; omega)) (Subsingleton.elim u ()))
    · rw [if_neg h]
      exact @card_eq_zero_of_isEmpty _ ⟨fun ⟨⟨y, _⟩, hy⟩ => by have := y.property; dsimp [base1D] at hy; omega⟩
  · apply hconst_iff (dr ≤ -2)
    intro n hn
    by_cases h : dr ≤ -2
    · rw [if_pos h, Nat.card_eq_one_iff_exists]
      refine ⟨⟨(⟨(1 - dr).toNat, by omega, by omega⟩, ()), by dsimp [base1D]; omega⟩, fun ⟨⟨y, u⟩, hy⟩ => ?_⟩
      exact Subtype.ext (Prod.ext (Subtype.ext (by dsimp [base1D] at hy; dsimp; omega)) (Subsingleton.elim u ()))
    · rw [if_neg h]
      exact @card_eq_zero_of_isEmpty _ ⟨fun ⟨⟨y, _⟩, hy⟩ => by have := y.property; dsimp [base1D] at hy; omega⟩
  · apply hconst_iff (dr ≤ -1)
    intro n hn
    by_cases h : dr ≤ -1
    · rw [if_pos h, Nat.card_eq_one_iff_exists]
      refine ⟨⟨(⟨(2 - dr).toNat, by omega, by omega⟩, ()), by dsimp [base1D]; omega⟩, fun ⟨⟨y, u⟩, hy⟩ => ?_⟩
      exact Subtype.ext (Prod.ext (Subtype.ext (by dsimp [base1D] at hy; dsimp; omega)) (Subsingleton.elim u ()))
    · rw [if_neg h]
      exact @card_eq_zero_of_isEmpty _ ⟨fun ⟨⟨y, _⟩, hy⟩ => by have := y.property; dsimp [base1D] at hy; omega⟩
  -- F x F: linear in n!
  · let lo : ℕ := (max (3 : ℤ) (3 - dr)).toNat
    let hiOff : ℕ := (max ((4 + h₁ : ℕ) : ℤ) ((4 + h₂ : ℕ) + dr)).toNat
    have hlo_eq : (lo : ℤ) = max (3 : ℤ) (3 - dr) := by dsimp [lo]; omega
    have hhi_eq : (hiOff : ℤ) = max ((4 + h₁ : ℕ) : ℤ) ((4 + h₂ : ℕ) + dr) := by dsimp [hiOff]; omega
    have hsum_le : lo + hiOff ≤ 11 := by omega
    have hcard : ∀ n, 12 ≤ n →
        (Nat.card {p : dom1D n .F h₁ × dom1D n .F h₂ //
          (base1D n .F h₂ p.2 : ℤ) - (base1D n .F h₁ p.1 : ℤ) = dr} : ℚ) =
        1 * (n : ℚ) + (-((lo + hiOff - 1 : ℕ) : ℚ)) := by
      intro n hn
      have heq : {p : dom1D n .F h₁ × dom1D n .F h₂ //
          (base1D n .F h₂ p.2 : ℤ) - (base1D n .F h₁ p.1 : ℤ) = dr} ≃
          Fin (n + 1 - lo - hiOff) :=
        { toFun := fun ⟨⟨x, y⟩, hxy⟩ =>
            ⟨x.val - lo, by have := x.property; have := y.property; dsimp [base1D] at hxy; omega⟩
          invFun := fun i =>
            ⟨(⟨i.val + lo, by have := i.isLt; omega, by have := i.isLt; omega⟩,
              ⟨((i.val + lo : ℕ) + dr).toNat, by have := i.isLt; omega, by have := i.isLt; omega⟩),
             by dsimp [base1D]; have := i.isLt; omega⟩
          left_inv := fun ⟨⟨x, y⟩, hxy⟩ => by
            apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
            · have := x.property; have := y.property; dsimp [base1D] at hxy; dsimp; omega
            · have := x.property; have := y.property; dsimp [base1D] at hxy; dsimp; omega
          right_inv := fun i => Fin.ext (by dsimp; omega) }
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fin]
      have hnat : (n + 1 - lo - hiOff) + (lo + hiOff - 1) = n := by omega
      have hq : ((n + 1 - lo - hiOff : ℕ) : ℚ) + ((lo + hiOff - 1 : ℕ) : ℚ) = (n : ℚ) := by
        exact_mod_cast hnat
      linarith
    exact isPolyLe_mono (by simp [dof1D])
      (isPolyLe_congr (fun n hn => (hcard n hn).symm)
        (isPolyLe_linear 1 (-((lo + hiOff - 1 : ℕ) : ℚ))))
  -- F x B2, B1, B0
  · apply hconst_iff (1 + (h₁ : ℤ) - (h₂ : ℤ) ≤ dr)
    intro n hn
    by_cases h : 1 + (h₁ : ℤ) - (h₂ : ℤ) ≤ dr
    · rw [if_pos h, Nat.card_eq_one_iff_exists]
      refine ⟨⟨(⟨((n - 3 - h₂ : ℕ) - dr).toNat, by omega, by omega⟩, ()), by dsimp [base1D]; omega⟩,
        fun ⟨⟨y, u⟩, hy⟩ => ?_⟩
      exact Subtype.ext (Prod.ext (Subtype.ext (by dsimp [base1D] at hy; dsimp; omega)) (Subsingleton.elim u ()))
    · rw [if_neg h]
      exact @card_eq_zero_of_isEmpty _ ⟨fun ⟨⟨y, _⟩, hy⟩ => by have := y.property; dsimp [base1D] at hy; omega⟩
  · apply hconst_iff (2 + (h₁ : ℤ) - (h₂ : ℤ) ≤ dr)
    intro n hn
    by_cases h : 2 + (h₁ : ℤ) - (h₂ : ℤ) ≤ dr
    · rw [if_pos h, Nat.card_eq_one_iff_exists]
      refine ⟨⟨(⟨((n - 2 - h₂ : ℕ) - dr).toNat, by omega, by omega⟩, ()), by dsimp [base1D]; omega⟩,
        fun ⟨⟨y, u⟩, hy⟩ => ?_⟩
      exact Subtype.ext (Prod.ext (Subtype.ext (by dsimp [base1D] at hy; dsimp; omega)) (Subsingleton.elim u ()))
    · rw [if_neg h]
      exact @card_eq_zero_of_isEmpty _ ⟨fun ⟨⟨y, _⟩, hy⟩ => by have := y.property; dsimp [base1D] at hy; omega⟩
  · apply hconst_iff (3 + (h₁ : ℤ) - (h₂ : ℤ) ≤ dr)
    intro n hn
    by_cases h : 3 + (h₁ : ℤ) - (h₂ : ℤ) ≤ dr
    · rw [if_pos h, Nat.card_eq_one_iff_exists]
      refine ⟨⟨(⟨((n - 1 - h₂ : ℕ) - dr).toNat, by omega, by omega⟩, ()), by dsimp [base1D]; omega⟩,
        fun ⟨⟨y, u⟩, hy⟩ => ?_⟩
      exact Subtype.ext (Prod.ext (Subtype.ext (by dsimp [base1D] at hy; dsimp; omega)) (Subsingleton.elim u ()))
    · rw [if_neg h]
      exact @card_eq_zero_of_isEmpty _ ⟨fun ⟨⟨y, _⟩, hy⟩ => by have := y.property; dsimp [base1D] at hy; omega⟩
  -- B2 x ...
  · exact hzero (fun n hn _ => by dsimp [base1D]; omega)
  · exact hzero (fun n hn _ => by dsimp [base1D]; omega)
  · exact hzero (fun n hn _ => by dsimp [base1D]; omega)
  -- B2 x F
  · apply hconst_iff (dr + 1 + (h₂ : ℤ) ≤ (h₁ : ℤ))
    intro n hn
    by_cases h : dr + 1 + (h₂ : ℤ) ≤ (h₁ : ℤ)
    · rw [if_pos h, Nat.card_eq_one_iff_exists]
      refine ⟨⟨((), ⟨((n - 3 - h₁ : ℕ) + dr).toNat, by omega, by omega⟩), by dsimp [base1D]; omega⟩,
        fun ⟨⟨u, y⟩, hy⟩ => ?_⟩
      exact Subtype.ext (Prod.ext (Subsingleton.elim u ()) (Subtype.ext (by dsimp [base1D] at hy; dsimp; omega)))
    · rw [if_neg h]
      exact @card_eq_zero_of_isEmpty _ ⟨fun ⟨⟨_, y⟩, hy⟩ => by have := y.property; dsimp [base1D] at hy; omega⟩
  -- B2 x B2, B1, B0
  · exact hunit_unit ((h₁ : ℤ) - h₂) (fun n hn _ => by dsimp [base1D]; omega) inferInstance inferInstance (fun _ => ⟨⟨()⟩, inferInstance, ⟨()⟩, inferInstance⟩)
  · exact hunit_unit (1 + (h₁ : ℤ) - h₂) (fun n hn _ => by dsimp [base1D]; omega) inferInstance inferInstance (fun _ => ⟨⟨()⟩, inferInstance, ⟨()⟩, inferInstance⟩)
  · exact hunit_unit (2 + (h₁ : ℤ) - h₂) (fun n hn _ => by dsimp [base1D]; omega) inferInstance inferInstance (fun _ => ⟨⟨()⟩, inferInstance, ⟨()⟩, inferInstance⟩)
  -- B1 x ...
  · exact hzero (fun n hn _ => by dsimp [base1D]; omega)
  · exact hzero (fun n hn _ => by dsimp [base1D]; omega)
  · exact hzero (fun n hn _ => by dsimp [base1D]; omega)
  -- B1 x F
  · apply hconst_iff (dr + 2 + (h₂ : ℤ) ≤ (h₁ : ℤ))
    intro n hn
    by_cases h : dr + 2 + (h₂ : ℤ) ≤ (h₁ : ℤ)
    · rw [if_pos h, Nat.card_eq_one_iff_exists]
      refine ⟨⟨((), ⟨((n - 2 - h₁ : ℕ) + dr).toNat, by omega, by omega⟩), by dsimp [base1D]; omega⟩,
        fun ⟨⟨u, y⟩, hy⟩ => ?_⟩
      exact Subtype.ext (Prod.ext (Subsingleton.elim u ()) (Subtype.ext (by dsimp [base1D] at hy; dsimp; omega)))
    · rw [if_neg h]
      exact @card_eq_zero_of_isEmpty _ ⟨fun ⟨⟨_, y⟩, hy⟩ => by have := y.property; dsimp [base1D] at hy; omega⟩
  -- B1 x B2, B1, B0
  · exact hunit_unit (-1 + (h₁ : ℤ) - h₂) (fun n hn _ => by dsimp [base1D]; omega) inferInstance inferInstance (fun _ => ⟨⟨()⟩, inferInstance, ⟨()⟩, inferInstance⟩)
  · exact hunit_unit ((h₁ : ℤ) - h₂) (fun n hn _ => by dsimp [base1D]; omega) inferInstance inferInstance (fun _ => ⟨⟨()⟩, inferInstance, ⟨()⟩, inferInstance⟩)
  · exact hunit_unit (1 + (h₁ : ℤ) - h₂) (fun n hn _ => by dsimp [base1D]; omega) inferInstance inferInstance (fun _ => ⟨⟨()⟩, inferInstance, ⟨()⟩, inferInstance⟩)
  -- B0 x ...
  · exact hzero (fun n hn _ => by dsimp [base1D]; omega)
  · exact hzero (fun n hn _ => by dsimp [base1D]; omega)
  · exact hzero (fun n hn _ => by dsimp [base1D]; omega)
  -- B0 x F
  · apply hconst_iff (dr + 3 + (h₂ : ℤ) ≤ (h₁ : ℤ))
    intro n hn
    by_cases h : dr + 3 + (h₂ : ℤ) ≤ (h₁ : ℤ)
    · rw [if_pos h, Nat.card_eq_one_iff_exists]
      refine ⟨⟨((), ⟨((n - 1 - h₁ : ℕ) + dr).toNat, by omega, by omega⟩), by dsimp [base1D]; omega⟩,
        fun ⟨⟨u, y⟩, hy⟩ => ?_⟩
      exact Subtype.ext (Prod.ext (Subsingleton.elim u ()) (Subtype.ext (by dsimp [base1D] at hy; dsimp; omega)))
    · rw [if_neg h]
      exact @card_eq_zero_of_isEmpty _ ⟨fun ⟨⟨_, y⟩, hy⟩ => by have := y.property; dsimp [base1D] at hy; omega⟩
  -- B0 x B2, B1, B0
  · exact hunit_unit (-2 + (h₁ : ℤ) - h₂) (fun n hn _ => by dsimp [base1D]; omega) inferInstance inferInstance (fun _ => ⟨⟨()⟩, inferInstance, ⟨()⟩, inferInstance⟩)
  · exact hunit_unit (-1 + (h₁ : ℤ) - h₂) (fun n hn _ => by dsimp [base1D]; omega) inferInstance inferInstance (fun _ => ⟨⟨()⟩, inferInstance, ⟨()⟩, inferInstance⟩)
  · exact hunit_unit ((h₁ : ℤ) - h₂) (fun n hn _ => by dsimp [base1D]; omega) inferInstance inferInstance (fun _ => ⟨⟨()⟩, inferInstance, ⟨()⟩, inferInstance⟩)

private def shapesNearAt (sh₁ sh₂ : Shape) (dr dc : ℤ) : Prop :=
  ∃ a ∈ sh₁.val, ∃ b ∈ sh₂.val,
    Int.natAbs ((a.1.val : ℤ) - (dr + b.1.val)) +
    Int.natAbs ((a.2.val : ℤ) - (dc + b.2.val)) ≤ 2

private lemma card_nearDominoPair_isPolyLe (τ₁ τ₂ : ClusterClass)
    (h1 : (classSh τ₁).val.card = 2) (h2 : (classSh τ₂).val.card = 2) :
    IsPolyLe (classDof τ₁ + classDof τ₂) (fun n =>
      if hn : 12 ≤ n then
        (Nat.card {p : ClassDom n τ₁ × ClassDom n τ₂ //
          ClustersNear (placeCluster hn τ₁ p.1) (placeCluster hn τ₂ p.2)} : ℚ)
      else 0) := by
  classical
  have hh₁ := shapeH_le_one_of_card_two (classSh τ₁) h1
  have hw₁ := shapeW_le_one_of_card_two (classSh τ₁) h1
  have hh₂ := shapeH_le_one_of_card_two (classSh τ₂) h2
  have hw₂ := shapeW_le_one_of_card_two (classSh τ₂) h2
  let Offs : Finset (ℤ × ℤ) :=
    (Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 3).filter fun d =>
      shapesNearAt (classSh τ₁) (classSh τ₂) d.1 d.2
  have hdecomp : ∀ n, 12 ≤ n →
      (if hn : 12 ≤ n then
        (Nat.card {p : ClassDom n τ₁ × ClassDom n τ₂ //
          ClustersNear (placeCluster hn τ₁ p.1) (placeCluster hn τ₂ p.2)} : ℚ)
       else 0) =
      ∑ d ∈ Offs,
        (Nat.card {p : dom1D n (classRM τ₁) (shapeH (classSh τ₁)) ×
                       dom1D n (classRM τ₂) (shapeH (classSh τ₂)) //
          (base1D n (classRM τ₂) (shapeH (classSh τ₂)) p.2 : ℤ) -
          (base1D n (classRM τ₁) (shapeH (classSh τ₁)) p.1 : ℤ) = d.1} : ℚ) *
        (Nat.card {p : dom1D n (classCM τ₁) (shapeW (classSh τ₁)) ×
                       dom1D n (classCM τ₂) (shapeW (classSh τ₂)) //
          (base1D n (classCM τ₂) (shapeW (classSh τ₂)) p.2 : ℤ) -
          (base1D n (classCM τ₁) (shapeW (classSh τ₁)) p.1 : ℤ) = d.2} : ℚ) := by
    intro n hn
    rw [dif_pos hn]
    -- Bijection with Sigma over d ∈ Offs!
    let R (d : ℤ) := {p : dom1D n (classRM τ₁) (shapeH (classSh τ₁)) ×
                          dom1D n (classRM τ₂) (shapeH (classSh τ₂)) //
      (base1D n (classRM τ₂) (shapeH (classSh τ₂)) p.2 : ℤ) -
      (base1D n (classRM τ₁) (shapeH (classSh τ₁)) p.1 : ℤ) = d}
    let C (d : ℤ) := {p : dom1D n (classCM τ₁) (shapeW (classSh τ₁)) ×
                          dom1D n (classCM τ₂) (shapeW (classSh τ₂)) //
      (base1D n (classCM τ₂) (shapeW (classSh τ₂)) p.2 : ℤ) -
      (base1D n (classCM τ₁) (shapeW (classSh τ₁)) p.1 : ℤ) = d}
    have hnear_iff : ∀ p : ClassDom n τ₁ × ClassDom n τ₂,
        ClustersNear (placeCluster hn τ₁ p.1) (placeCluster hn τ₂ p.2) ↔
        ((base1D n (classRM τ₂) (shapeH (classSh τ₂)) p.2.1 : ℤ) -
         (base1D n (classRM τ₁) (shapeH (classSh τ₁)) p.1.1 : ℤ),
         (base1D n (classCM τ₂) (shapeW (classSh τ₂)) p.2.2 : ℤ) -
         (base1D n (classCM τ₁) (shapeW (classSh τ₁)) p.1.2 : ℤ)) ∈ Offs := by
      intro p
      constructor
      · rintro ⟨q₁, hq₁, q₂, hq₂, hnq⟩
        obtain ⟨a, ha, hq1r, hq1c⟩ := (mem_placeCluster hn τ₁ p.1 q₁).mp hq₁
        obtain ⟨b, hb, hq2r, hq2c⟩ := (mem_placeCluster hn τ₂ p.2 q₂).mp hq₂
        rw [nearP_iff_l1] at hnq
        have ha1 : a.1.val ≤ 1 := (Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.1.val) ha).trans hh₁
        have ha2 : a.2.val ≤ 1 := (Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.2.val) ha).trans hw₁
        have hb1 : b.1.val ≤ 1 := (Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.1.val) hb).trans hh₂
        have hb2 : b.2.val ≤ 1 := (Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.2.val) hb).trans hw₂
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
          ⟨a, ha, b, hb, by omega⟩⟩
      · intro hmem
        obtain ⟨_, a, ha, b, hb, hdist⟩ := Finset.mem_filter.mp hmem
        have ha1 : a.1.val ≤ shapeH (classSh τ₁) := Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.1.val) ha
        have ha2 : a.2.val ≤ shapeW (classSh τ₁) := Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.2.val) ha
        have hb1 : b.1.val ≤ shapeH (classSh τ₂) := Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.1.val) hb
        have hb2 : b.2.val ≤ shapeW (classSh τ₂) := Finset.le_sup (f := fun z : Fin 5 × Fin 5 => z.2.val) hb
        have hbr1 := base1D_bounds hn (classRM τ₁) (shapeH_le_four (classSh τ₁)) p.1.1
        have hbc1 := base1D_bounds hn (classCM τ₁) (shapeW_le_four (classSh τ₁)) p.1.2
        have hbr2 := base1D_bounds hn (classRM τ₂) (shapeH_le_four (classSh τ₂)) p.2.1
        have hbc2 := base1D_bounds hn (classCM τ₂) (shapeW_le_four (classSh τ₂)) p.2.2
        let q₁ : Pt n := (⟨base1D n (classRM τ₁) (shapeH (classSh τ₁)) p.1.1 + a.1.val, by omega⟩,
                          ⟨base1D n (classCM τ₁) (shapeW (classSh τ₁)) p.1.2 + a.2.val, by omega⟩)
        let q₂ : Pt n := (⟨base1D n (classRM τ₂) (shapeH (classSh τ₂)) p.2.1 + b.1.val, by omega⟩,
                          ⟨base1D n (classCM τ₂) (shapeW (classSh τ₂)) p.2.2 + b.2.val, by omega⟩)
        refine ⟨q₁, (mem_placeCluster hn τ₁ p.1 q₁).mpr ⟨a, ha, rfl, rfl⟩,
                q₂, (mem_placeCluster hn τ₂ p.2 q₂).mpr ⟨b, hb, rfl, rfl⟩, ?_⟩
        rw [nearP_iff_l1]; dsimp [q₁, q₂]; omega
    have heq : {p : ClassDom n τ₁ × ClassDom n τ₂ //
        ClustersNear (placeCluster hn τ₁ p.1) (placeCluster hn τ₂ p.2)} ≃
        Σ d : Offs, R d.val.1 × C d.val.2 :=
      { toFun := fun ⟨p, hp⟩ =>
          ⟨⟨((base1D n (classRM τ₂) (shapeH (classSh τ₂)) p.2.1 : ℤ) -
             (base1D n (classRM τ₁) (shapeH (classSh τ₁)) p.1.1 : ℤ),
             (base1D n (classCM τ₂) (shapeW (classSh τ₂)) p.2.2 : ℤ) -
             (base1D n (classCM τ₁) (shapeW (classSh τ₁)) p.1.2 : ℤ)), (hnear_iff p).mp hp⟩,
           (⟨(p.1.1, p.2.1), rfl⟩, ⟨(p.1.2, p.2.2), rfl⟩)⟩
        invFun := fun ⟨⟨d, hd⟩, (⟨(r1, r2), hr⟩, ⟨(c1, c2), hc⟩)⟩ =>
          ⟨((r1, c1), (r2, c2)), (hnear_iff ((r1, c1), (r2, c2))).mpr (by dsimp; rw [hr, hc]; exact hd)⟩
        left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ => rfl
        right_inv := fun ⟨⟨⟨d1, d2⟩, hd⟩, (⟨(r1, r2), hr⟩, ⟨(c1, c2), hc⟩)⟩ => by
          dsimp at hr hc; subst hr; subst hc; rfl }
    rw [Nat.card_congr heq, Nat.card_sigma,
      Finset.sum_coe_sort Offs (fun d => Nat.card (R d.1 × C d.2)), Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [Nat.card_prod, Nat.cast_mul]
  refine isPolyLe_congr (fun n hn => (hdecomp n hn).symm) ?_
  apply isPolyLe_sum Offs (classDof τ₁ + classDof τ₂)
  intro d hd
  have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hd).1
  have hr := Finset.mem_Icc.mp hmem.1
  have hc := Finset.mem_Icc.mp hmem.2
  have hpR := card_pair1D_isPolyLe (classRM τ₁) (classRM τ₂) hh₁ hh₂ d.1 hr
  have hpC := card_pair1D_isPolyLe (classCM τ₁) (classCM τ₂) hw₁ hw₂ d.2 hc
  have hdeg : (dof1D (classRM τ₁) + dof1D (classRM τ₂)) +
      (dof1D (classCM τ₁) + dof1D (classCM τ₂)) = classDof τ₁ + classDof τ₂ := by
    unfold classDof; ring
  rw [← hdeg]
  exact isPolyLe_mul hpR hpC

private lemma card_conflictTuple_isPolyLe {k : ℕ} (τ : GoodTuples k) (G : SimpleGraph (Fin k)) :
    IsPolyLe 4 (fun n => if hn : 12 ≤ n then (Nat.card (ConflictTuple hn τ.val G) : ℚ) else 0) := by
  classical
  -- Check if G is a matching of dominoes!
  by_cases hmatch : (∀ a b c : Fin k, G.Adj a b → G.Adj b c → a = c) ∧
      (∀ a b : Fin k, G.Adj a b → (classSh (τ.val a)).val.card = 2 ∧ (classSh (τ.val b)).val.card = 2)
  · -- Partition Fin k into isolated vertices and ordered edges (a < b with G.Adj a b)!
    let Iso : Finset (Fin k) := Finset.univ.filter fun a => ∀ b, ¬ G.Adj a b
    let Pairs : Finset (Fin k × Fin k) :=
      (Finset.univ ×ˢ Finset.univ).filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2
    have hdeg_sum : (∑ a ∈ Iso, classDof (τ.val a)) +
        (∑ p ∈ Pairs, (classDof (τ.val p.1) + classDof (τ.val p.2))) =
        ∑ a : Fin k, classDof (τ.val a) := by
      have huniq : ∀ a : Fin k, a ∉ Iso → ∃! b : Fin k, G.Adj a b := by
        intro a ha
        simp only [Iso, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at ha
        obtain ⟨b, hab⟩ := ha
        exact ⟨b, hab, fun c hac => hmatch.1 c a b (G.symm.symm _ _ hac) hab⟩
      -- Split ∑ a : Fin k into Iso + left endpoints + right endpoints!
      let L : Finset (Fin k) := Finset.univ.filter fun a => ∃ b, a < b ∧ G.Adj a b
      let R : Finset (Fin k) := Finset.univ.filter fun b => ∃ a, a < b ∧ G.Adj a b
      have hpart1 : ∀ a : Fin k, a ∈ Iso ∨ a ∈ L ∨ a ∈ R := by
        intro a
        by_cases hi : a ∈ Iso
        · exact Or.inl hi
        · obtain ⟨b, hab, _⟩ := huniq a hi
          rcases lt_trichotomy a b with hlt | heq | hgt
          · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hlt, hab⟩))
          · exact absurd heq (G.ne_of_adj hab)
          · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hgt, G.symm.symm _ _ hab⟩))
      have hd_IL : Disjoint Iso L := Finset.disjoint_left.mpr fun a h1 h2 => by
        obtain ⟨_, b, _, hab⟩ := Finset.mem_filter.mp h2
        exact (Finset.mem_filter.mp h1).2 b hab
      have hd_IR : Disjoint Iso R := Finset.disjoint_left.mpr fun a h1 h2 => by
        obtain ⟨_, b, _, hab⟩ := Finset.mem_filter.mp h2
        exact (Finset.mem_filter.mp h1).2 b (G.symm.symm _ _ hab)
      have hd_LR : Disjoint L R := Finset.disjoint_left.mpr fun a h1 h2 => by
        obtain ⟨_, b, hlt1, hab1⟩ := Finset.mem_filter.mp h1
        obtain ⟨_, c, hlt2, hca2⟩ := Finset.mem_filter.mp h2
        have := hmatch.1 b a c (G.symm.symm _ _ hab1) (G.symm.symm _ _ hca2)
        subst this; exact lt_asymm hlt1 hlt2
      have huniv : Iso ∪ L ∪ R = Finset.univ := by
        ext a; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        rcases hpart1 a with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      have hL_eq : ∑ p ∈ Pairs, classDof (τ.val p.1) = ∑ a ∈ L, classDof (τ.val a) := by
        refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro p hp
          obtain ⟨_, hlt, hadj⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2, hlt, hadj⟩
        · intro p₁ hp₁ p₂ hp₂ h1
          obtain ⟨_, _, h1a⟩ := Finset.mem_filter.mp hp₁
          obtain ⟨_, _, h2a⟩ := Finset.mem_filter.mp hp₂
          have h2 : p₁.2 = p₂.2 := hmatch.1 p₁.2 p₁.1 p₂.2 (G.symm.symm _ _ h1a) (h1 ▸ h2a)
          exact Prod.ext h1 h2
        · intro a ha
          obtain ⟨_, b, hlt, hadj⟩ := Finset.mem_filter.mp ha
          exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt, hadj⟩, rfl⟩
      have hR_eq : ∑ p ∈ Pairs, classDof (τ.val p.2) = ∑ b ∈ R, classDof (τ.val b) := by
        refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro p hp
          obtain ⟨_, hlt, hadj⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1, hlt, hadj⟩
        · intro p₁ hp₁ p₂ hp₂ h2
          obtain ⟨_, _, h1a⟩ := Finset.mem_filter.mp hp₁
          obtain ⟨_, _, h2a⟩ := Finset.mem_filter.mp hp₂
          have h1 : p₁.1 = p₂.1 := hmatch.1 p₁.1 p₁.2 p₂.1 h1a (h2 ▸ G.symm.symm _ _ h2a)
          exact Prod.ext h1 h2
        · intro b hb
          obtain ⟨_, a, hlt, hadj⟩ := Finset.mem_filter.mp hb
          exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt, hadj⟩, rfl⟩
      have hsum_all : ∑ a ∈ Iso ∪ L ∪ R, classDof (τ.val a) =
          ∑ a ∈ (Finset.univ : Finset (Fin k)), classDof (τ.val a) := by
        rw [huniv]
      rw [Finset.sum_add_distrib, hL_eq, hR_eq, ← hsum_all,
        Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd_IR, hd_LR⟩),
        Finset.sum_union hd_IL]
      ring
    -- Factor Nat.card (ConflictTuple hn τ.val G) as product over Iso and Pairs!
    have hfactor : ∀ n, 12 ≤ n →
        (if hn : 12 ≤ n then (Nat.card (ConflictTuple hn τ.val G) : ℚ) else 0) =
        (∏ a ∈ Iso, (Nat.card (ClassDom n (τ.val a)) : ℚ)) *
        (∏ p ∈ Pairs, if hn : 12 ≤ n then
          (Nat.card {q : ClassDom n (τ.val p.1) × ClassDom n (τ.val p.2) //
            ClustersNear (placeCluster hn (τ.val p.1) q.1) (placeCluster hn (τ.val p.2) q.2)} : ℚ)
         else 0) := by
      intro n hn
      rw [dif_pos hn]
      simp_rw [dif_pos hn]
      -- Build the bijection between ConflictTuple hn τ.val G and
      -- (∀ a : Iso, ClassDom n (τ.val a.val)) × (∀ p : Pairs, NearPair p)
      let IsoDom := ∀ a : Iso, ClassDom n (τ.val a.val)
      let PairDom := ∀ p : Pairs,
        {q : ClassDom n (τ.val p.val.1) × ClassDom n (τ.val p.val.2) //
          ClustersNear (placeCluster hn (τ.val p.val.1) q.1) (placeCluster hn (τ.val p.val.2) q.2)}
      have huniq : ∀ a : Fin k, a ∉ Iso → ∃! b : Fin k, G.Adj a b := by
        intro a ha
        simp only [Iso, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at ha
        obtain ⟨b, hab⟩ := ha
        exact ⟨b, hab, fun c hac => hmatch.1 c a b (G.symm.symm _ _ hac) hab⟩
      have heq : ConflictTuple hn τ.val G ≃ IsoDom × PairDom :=
        { toFun := fun ⟨x, hx⟩ =>
            (fun a => x a.val,
             fun p => ⟨(x p.val.1, x p.val.2), hx p.val.1 p.val.2 (Finset.mem_filter.mp p.property).2.2⟩)
          invFun := fun ⟨fI, fP⟩ =>
            ⟨fun a =>
              if hi : a ∈ Iso then fI ⟨a, hi⟩
              else
                let b := (huniq a hi).choose
                have hab : G.Adj a b := (huniq a hi).choose_spec.1
                if hlt : a < b then
                  (fP ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt, hab⟩⟩).val.1
                else
                  have hgt : b < a := lt_of_le_of_ne (not_lt.mp hlt) (G.ne_of_adj hab).symm
                  (fP ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hgt, G.symm.symm _ _ hab⟩⟩).val.2,
             by
               intro a b hab
               have hna : a ∉ Iso := fun hi => (Finset.mem_filter.mp hi).2 b hab
               have hnb : b ∉ Iso := fun hi => (Finset.mem_filter.mp hi).2 a (G.symm.symm _ _ hab)
               have hba : (huniq a hna).choose = b :=
                 (huniq a hna).choose_spec.2 b hab |>.symm
               have hab' : (huniq b hnb).choose = a :=
                 (huniq b hnb).choose_spec.2 a (G.symm.symm _ _ hab) |>.symm
               simp only [hna, hnb, ↓reduceDIte]
               rcases lt_or_gt_of_ne (G.ne_of_adj hab) with hlt | hgt
               · have h1 : a < (huniq a hna).choose := hba.symm ▸ hlt
                 have h2 : ¬ b < (huniq b hnb).choose := by rw [hab']; exact not_lt.mpr hlt.le
                 simp only [h1, h2, ↓reduceDIte]
                 let q1 : Pairs := ⟨(a, (huniq a hna).choose),
                   Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h1, (huniq a hna).choose_spec.1⟩⟩
                 let q2 : Pairs := ⟨((huniq b hnb).choose, b),
                   Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
                     lt_of_le_of_ne (not_lt.mp h2) (G.ne_of_adj (huniq b hnb).choose_spec.1).symm,
                     G.symm.symm _ _ (huniq b hnb).choose_spec.1⟩⟩
                 let qab : Pairs := ⟨(a, b),
                   Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt, hab⟩⟩
                 have he1 : q1 = qab := Subtype.ext (Prod.ext rfl hba)
                 have he2 : q2 = qab := Subtype.ext (Prod.ext hab' rfl)
                 have hp1 : (fP q1).val.1 = (fP qab).val.1 := by
                   have htmp : ∀ (u v : Pairs) (h : u = v), HEq (fP u).val.1 (fP v).val.1 := by
                     rintro u _ rfl; rfl
                   exact eq_of_heq (htmp q1 qab he1)
                 have hp2 : (fP q2).val.2 = (fP qab).val.2 := by
                   have htmp : ∀ (u v : Pairs) (h : u = v), HEq (fP u).val.2 (fP v).val.2 := by
                     rintro u _ rfl; rfl
                   exact eq_of_heq (htmp q2 qab he2)
                 change ClustersNear (placeCluster hn (τ.val a) (fP q1).val.1)
                   (placeCluster hn (τ.val b) (fP q2).val.2)
                 rw [hp1, hp2]
                 exact (fP qab).property
               · have h1 : ¬ a < (huniq a hna).choose := by rw [hba]; exact not_lt.mpr hgt.le
                 have h2 : b < (huniq b hnb).choose := hab'.symm ▸ hgt
                 simp only [h1, h2, ↓reduceDIte]
                 let q1 : Pairs := ⟨((huniq a hna).choose, a),
                   Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
                     lt_of_le_of_ne (not_lt.mp h1) (G.ne_of_adj (huniq a hna).choose_spec.1).symm,
                     G.symm.symm _ _ (huniq a hna).choose_spec.1⟩⟩
                 let q2 : Pairs := ⟨(b, (huniq b hnb).choose),
                   Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h2, (huniq b hnb).choose_spec.1⟩⟩
                 let qba : Pairs := ⟨(b, a),
                   Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hgt, G.symm.symm _ _ hab⟩⟩
                 have he1 : q1 = qba := Subtype.ext (Prod.ext hba rfl)
                 have he2 : q2 = qba := Subtype.ext (Prod.ext rfl hab')
                 have hp1 : (fP q1).val.2 = (fP qba).val.2 := by
                   have htmp : ∀ (u v : Pairs) (h : u = v), HEq (fP u).val.2 (fP v).val.2 := by
                     rintro u _ rfl; rfl
                   exact eq_of_heq (htmp q1 qba he1)
                 have hp2 : (fP q2).val.1 = (fP qba).val.1 := by
                   have htmp : ∀ (u v : Pairs) (h : u = v), HEq (fP u).val.1 (fP v).val.1 := by
                     rintro u _ rfl; rfl
                   exact eq_of_heq (htmp q2 qba he2)
                 change ClustersNear (placeCluster hn (τ.val a) (fP q1).val.2)
                   (placeCluster hn (τ.val b) (fP q2).val.1)
                 rw [hp1, hp2]
                 obtain ⟨u, hu, v, hv, hnuv⟩ := (fP qba).property
                 exact ⟨v, hv, u, hu, nearP_symm hnuv⟩⟩
          left_inv := fun ⟨x, hx⟩ => by
            apply Subtype.ext; funext a
            by_cases hi : a ∈ Iso
            · simp [hi]
            · simp only [hi, ↓reduceDIte]
              split_ifs <;> rfl
          right_inv := fun ⟨fI, fP⟩ => by
            apply Prod.ext
            · funext ⟨a, ha⟩; simp [ha]
            · funext ⟨⟨a, b⟩, hab⟩
              obtain ⟨_, hlt, hadj⟩ := Finset.mem_filter.mp hab
              have hna : a ∉ Iso := fun hi => (Finset.mem_filter.mp hi).2 b hadj
              have hnb : b ∉ Iso := fun hi => (Finset.mem_filter.mp hi).2 a (G.symm.symm _ _ hadj)
              have hba : (huniq a hna).choose = b := (huniq a hna).choose_spec.2 b hadj |>.symm
              have hab' : (huniq b hnb).choose = a := (huniq b hnb).choose_spec.2 a (G.symm.symm _ _ hadj) |>.symm
              apply Subtype.ext; apply Prod.ext
              · dsimp; simp only [hna, ↓reduceDIte]
                have h1 : a < (huniq a hna).choose := hba.symm ▸ hlt
                simp only [h1, ↓reduceDIte]
                let q1 : Pairs := ⟨(a, (huniq a hna).choose),
                  Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h1, (huniq a hna).choose_spec.1⟩⟩
                have he1 : q1 = ⟨(a, b), hab⟩ := Subtype.ext (Prod.ext rfl hba)
                have htmp : ∀ (u v : Pairs) (h : u = v), HEq (fP u).val.1 (fP v).val.1 := by
                  rintro u _ rfl; rfl
                exact eq_of_heq (htmp q1 ⟨(a, b), hab⟩ he1)
              · dsimp; simp only [hnb, ↓reduceDIte]
                have h2 : ¬ b < (huniq b hnb).choose := by rw [hab']; exact not_lt.mpr hlt.le
                simp only [h2, ↓reduceDIte]
                let q2 : Pairs := ⟨((huniq b hnb).choose, b),
                  Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
                    lt_of_le_of_ne (not_lt.mp h2) (G.ne_of_adj (huniq b hnb).choose_spec.1).symm,
                    G.symm.symm _ _ (huniq b hnb).choose_spec.1⟩⟩
                have he2 : q2 = ⟨(a, b), hab⟩ := Subtype.ext (Prod.ext hab' rfl)
                have htmp : ∀ (u v : Pairs) (h : u = v), HEq (fP u).val.2 (fP v).val.2 := by
                  rintro u _ rfl; rfl
                exact eq_of_heq (htmp q2 ⟨(a, b), hab⟩ he2) }
      rw [Nat.card_congr heq, Nat.card_prod, Nat.cast_mul]
      rw [Nat.card_pi, Nat.card_pi,
        Finset.prod_coe_sort Iso (fun a => Nat.card (ClassDom n (τ.val a))),
        Finset.prod_coe_sort Pairs (fun p => Nat.card {q : ClassDom n (τ.val p.1) × ClassDom n (τ.val p.2) //
          ClustersNear (placeCluster hn (τ.val p.1) q.1) (placeCluster hn (τ.val p.2) q.2)}),
        Nat.cast_prod, Nat.cast_prod]
    have hpolyI := isPolyLe_prod Iso (fun a => classDof (τ.val a))
      (fun a n => (Nat.card (ClassDom n (τ.val a)) : ℚ))
      (fun a _ => card_classDom_isPolyLe (τ.val a))
    have hpolyP := isPolyLe_prod Pairs (fun p => classDof (τ.val p.1) + classDof (τ.val p.2))
      (fun p n => if hn : 12 ≤ n then
        (Nat.card {q : ClassDom n (τ.val p.1) × ClassDom n (τ.val p.2) //
          ClustersNear (placeCluster hn (τ.val p.1) q.1) (placeCluster hn (τ.val p.2) q.2)} : ℚ)
       else 0)
      (fun p hp => by
        have hadj := (Finset.mem_filter.mp hp).2.2
        have hdom := hmatch.2 p.1 p.2 hadj
        exact card_nearDominoPair_isPolyLe (τ.val p.1) (τ.val p.2) hdom.1 hdom.2)
    have hprod := isPolyLe_mul hpolyI hpolyP
    rw [hdeg_sum] at hprod
    exact isPolyLe_mono (goodTuples_dof_le_four τ)
      (isPolyLe_congr (fun n hn => (hfactor n hn).symm) hprod)
  · -- Not a matching of dominoes -> ConflictTuple is EMPTY for all n ≥ 12!
    have hempty : ∀ n, 12 ≤ n →
        (if hn : 12 ≤ n then (Nat.card (ConflictTuple hn τ.val G) : ℚ) else 0) = 0 := by
      intro n hn
      rw [dif_pos hn]
      suffices IsEmpty (ConflictTuple hn τ.val G) by
        rw [card_eq_zero_of_isEmpty]; simp
      refine ⟨fun ⟨x, hx⟩ => ?_⟩
      by_cases hdeg : ∀ a b c : Fin k, G.Adj a b → G.Adj b c → a = c
      · -- Some edge connects non-dominoes!
        have hnotdom : ¬ ∀ a b : Fin k, G.Adj a b →
            (classSh (τ.val a)).val.card = 2 ∧ (classSh (τ.val b)).val.card = 2 :=
          fun h => hmatch ⟨hdeg, h⟩
        push Not at hnotdom
        obtain ⟨a, b, hab, hnd⟩ := hnotdom
        have hne : a ≠ b := G.ne_of_adj hab
        have hw : ∀ r ≤ 3, ∀ t ≤ 3,
            (placeCluster hn (τ.val a) (x a) ∩ winP n r t).card +
            (placeCluster hn (τ.val b) (x b) ∩ winP n r t).card ≤ 4 := by
          intro r hr t ht
          rw [placeCluster_weight hn (τ.val a) (x a) ⟨r, by omega⟩ ⟨t, by omega⟩,
              placeCluster_weight hn (τ.val b) (x b) ⟨r, by omega⟩ ⟨t, by omega⟩]
          have hsub : ({a, b} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset (f := fun i => weightMat (τ.val i) ⟨r, by omega⟩ ⟨t, by omega⟩) hsub
          rw [Finset.sum_pair hne, τ.property ⟨r, by omega⟩ ⟨t, by omega⟩] at hle
          exact hle
        obtain ⟨hc1, hc2⟩ := near_sum_card_le_four hn
          (placeCluster_valid hn _ _) (placeCluster_valid hn _ _) (hx a b hab) hw
        rw [card_placeCluster] at hc1 hc2
        exact hnd hc1 hc2
      · -- Some vertex b has two distinct neighbors a ≠ c!
        push Not at hdeg
        obtain ⟨a, b, c, hab, hbc, hac⟩ := hdeg
        have hne_ab : a ≠ b := G.ne_of_adj hab
        have hne_bc : b ≠ c := G.ne_of_adj hbc
        have hw : ∀ r ≤ 3, ∀ t ≤ 3,
            (placeCluster hn (τ.val a) (x a) ∩ winP n r t).card +
            (placeCluster hn (τ.val b) (x b) ∩ winP n r t).card +
            (placeCluster hn (τ.val c) (x c) ∩ winP n r t).card ≤ 4 := by
          intro r hr t ht
          rw [placeCluster_weight hn (τ.val a) (x a) ⟨r, by omega⟩ ⟨t, by omega⟩,
              placeCluster_weight hn (τ.val b) (x b) ⟨r, by omega⟩ ⟨t, by omega⟩,
              placeCluster_weight hn (τ.val c) (x c) ⟨r, by omega⟩ ⟨t, by omega⟩]
          have hsub : ({a, b, c} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset (f := fun i => weightMat (τ.val i) ⟨r, by omega⟩ ⟨t, by omega⟩) hsub
          rw [Finset.sum_insert (by simp [hne_ab, hac]), Finset.sum_pair hne_bc,
            τ.property ⟨r, by omega⟩ ⟨t, by omega⟩] at hle
          omega
        exact no_near_triple hn
          (placeCluster_valid hn _ _) (placeCluster_valid hn _ _) (placeCluster_valid hn _ _)
          (hx a b hab) (hx b c hbc) hw
    exact isPolyLe_mono (Nat.zero_le 4)
      (isPolyLe_congr (fun n hn => (hempty n hn).symm) (isPolyLe_const 0))

private lemma main_isPolyLe_four :
    IsPolyLe 4 (fun n => (Nat.card {F : Finset (Finset (Pt n)) // AdmissibleP n F} : ℚ)) := by
  classical
  have heq : ∀ n, 12 ≤ n →
      (Nat.card {F : Finset (Finset (Pt n)) // AdmissibleP n F} : ℚ) =
      ∑ k ∈ Finset.Icc 1 8, (1 / (k.factorial : ℚ)) *
        ∑ τ : GoodTuples k, ∑ G : SimpleGraph (Fin k),
          (-1 : ℚ) ^ G.edgeFinset.card *
            (if hn : 12 ≤ n then (Nat.card (ConflictTuple hn τ.val G) : ℚ) else 0) := by
    intro n hn
    rw [card_admissible_eq_sum hn]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    apply Finset.sum_congr rfl
    intro τ _
    rw [card_sepTuple_eq_IE hn τ.val]
    apply Finset.sum_congr rfl
    intro G _
    rw [dif_pos hn]
  refine isPolyLe_congr (fun n hn => (heq n hn).symm) ?_
  apply isPolyLe_sum (Finset.Icc 1 8) 4
  intro k _
  apply isPolyLe_smul
  apply isPolyLe_sum (Finset.univ : Finset (GoodTuples k)) 4
  intro τ _
  apply isPolyLe_sum (Finset.univ : Finset (SimpleGraph (Fin k))) 4
  intro G _
  apply isPolyLe_smul
  exact card_conflictTuple_isPolyLe τ G

end OeisA146123H1Proof

theorem OMA.solution : OMA.R_oeis_a146123_R1.H1 := by
  obtain ⟨c₄, c₃, c₂, c₁, c₀, hpoly⟩ :=
    OeisA146123H1Proof.exists_quartic_of_isPolyLe_four OeisA146123H1Proof.main_isPolyLe_four
  refine ⟨c₄, c₃, c₂, c₁, c₀, fun n hn => ?_⟩
  have h := hpoly n hn
  have hcard : Nat.card {F : Finset (Finset (Fin n × Fin n)) //
      (∀ c ∈ F, (c.Nonempty ∧ ∀ d : Finset (Fin n × Fin n), d.Nonempty → d ⊆ c →
        (∀ p ∈ d, ∀ q ∈ c, (p = q ∨ Adj p q ∨ ∃ z, Adj p z ∧ Adj z q) → q ∈ d) → d = c) ∧
        c.card ≤ 4 ∧ ∀ p, ∃ q, Adj p q ∧ (q ∈ c ↔ p ∈ c)) ∧
      (∀ c ∈ F, ∀ d ∈ F, ∀ p ∈ c, ∀ q ∈ d,
        (p = q ∨ Adj p q ∨ ∃ z, Adj p z ∧ Adj z q) → c = d) ∧
      ∀ r ≤ 3, ∀ t ≤ 3, (∑ c ∈ F, (c ∩ Finset.univ.filter fun p : Fin n × Fin n =>
        r ≤ p.1.val ∧ p.1.val < r + (n - 3) ∧ t ≤ p.2.val ∧ p.2.val < t + (n - 3)).card) = 4} =
      Nat.card {F : Finset (Finset (OeisA146123H1Proof.Pt n)) //
        OeisA146123H1Proof.AdmissibleP n F} := by
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight fun F => ?_
    simp only [OeisA146123H1Proof.AdmissibleP, OeisA146123H1Proof.ValidCluster,
      OeisA146123H1Proof.ConnectedP, OeisA146123H1Proof.GoodP,
      OeisA146123H1Proof.ClustersNear, OeisA146123H1Proof.NearP, OeisA146123H1Proof.winP]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, fun c hc d hd ⟨p, hp, q, hq, hnpq⟩ => h2 c hc d hd p hp q hq hnpq, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, fun c hc d hd p hp q hq hnpq => h2 c hc d hd ⟨p, hp, q, hq, hnpq⟩, h3⟩
  dsimp only
  rw [hcard]
  exact h
