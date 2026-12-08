import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1
import Mathlib

-- Proof of Erdos1191.erdos_1191.parts.i.R2.H1.R3.H1.R1.H1
-- Credit: @tharunekam

/-! A positive and bounded critical profile has a positive and bounded single
integer mean of the actual lower gap endpoints. The finite Sidon difference
and one-interval estimates inside CanonicalInput are credited to
connoranderson, canonical R3.H2.R1 (PR 18715, blob
8431b34d761f2698549274618f24dfde595cad6c); its dyadic count also credits
Ronandt (PR 772). The finite population-energy argument uses the
shifted-window method of O'Bryant, arXiv:2606.28651. Square-root block
weights occur in the classical Erdős bound. All additional dependencies of
the single-sum transport are included below under one local namespace. -/

namespace W96RegularEndpoint

namespace CanonicalInput
open Finset
open scoped Classical

lemma sidon_diff_inj {A : Set ℕ} (hA : IsSidon A)
    {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₂ : b₂ ∈ A)
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (heq : b₁ - a₁ = b₂ - a₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hsum : b₁ + a₂ = b₂ + a₁ := by omega
  rcases hA b₁ hb₁ b₂ hb₂ a₂ ha₂ a₁ ha₁ hsum with ⟨hb, ha⟩ | ⟨hba, _⟩
  · exact ⟨ha.symm, hb⟩
  · omega

lemma sidonCount_mul_pred_le {A : Set ℕ} (hA : IsSidon A) (n : ℕ) :
    ((Finset.Icc 1 n).filter (· ∈ A)).card * (((Finset.Icc 1 n).filter (· ∈ A)).card - 1) ≤ 2 * n := by
  let S : Finset ℕ := (Finset.Icc 1 n).filter (· ∈ A)
  let P : Finset (ℕ × ℕ) := (S ×ˢ S).filter (fun p => p.1 < p.2)
  have hP_le : P.card ≤ n := by
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (P : Set (ℕ × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product, S] at hp₁ hp₂
      have ⟨h1, h2⟩ := sidon_diff_inj hA hp₁.1.1.2 hp₁.1.2.2 hp₂.1.1.2 hp₂.1.2.2 hp₁.2 hp₂.2 heq
      exact Prod.ext h1 h2
    have hmaps : Set.MapsTo (fun p : ℕ × ℕ => p.2 - p.1) (P : Set (ℕ × ℕ))
        (Finset.Icc 1 n : Set ℕ) := by
      intro p hp
      simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product, S,
        Finset.mem_Icc] at hp ⊢
      omega
    have hle := Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.2 - p.1) hmaps hinj
    simpa using hle
  have h2P : 2 * P.card = S.card * (S.card - 1) := by
    let Q : Finset (ℕ × ℕ) := (S ×ˢ S).filter (fun p => p.2 < p.1)
    have hdisj : Disjoint P Q := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      omega
    have hunion : P ∪ Q = S.offDiag := by
      ext ⟨a, b⟩
      simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
      constructor
      · rintro (⟨⟨ha, hb⟩, hlt⟩ | ⟨⟨ha, hb⟩, hlt⟩)
        · exact ⟨ha, hb, ne_of_lt hlt⟩
        · exact ⟨ha, hb, ne_of_gt hlt⟩
      · rintro ⟨ha, hb, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact Or.inl ⟨⟨ha, hb⟩, hlt⟩
        · exact Or.inr ⟨⟨ha, hb⟩, hlt⟩
    have hPQ : P.card = Q.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [P, Q, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq
        simp only [P, Q, Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨(q.2, q.1), ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩
    have hoff : S.offDiag.card = S.card * S.card - S.card := Finset.offDiag_card S
    have hcard : P.card + Q.card = S.offDiag.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hmul : S.card * (S.card - 1) = S.card * S.card - S.card := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  change S.card * (S.card - 1) ≤ 2 * n
  omega


lemma annulus_population_reserve (E D : Finset ℕ) (u L r : ℕ)
    (hr : 0 < r) (hI : ∀ a ∈ E, u ≤ a ∧ a < u+L)
    (hS : IsSidon (E : Set ℕ))
    (hD : ∀ a ∈ E, ∀ b ∈ E, a < b → b-a < r → b-a ∈ D) :
    (r * E.card)^2 ≤ (L+r-1) * (r * E.card + 2 * ∑ d ∈ D, (r-d)) := by
  let Z := Ico u (u+(L+r-1))
  let W (z : ℕ) := E.filter (fun a => a ≤ z ∧ z < a+r)
  have hcount : (∑ z ∈ Z, (W z).card) = r * E.card := by
    have cell (a : ℕ) (ha : a ∈ E) : Z.filter (fun z => a ≤ z ∧ z < a+r) = Ico a (a+r) := by
      ext z
      have := hI a ha
      simp only [Z, mem_filter, mem_Ico]
      omega
    simp_rw [W, card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _a ∈ E, r := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [← Finset.sum_filter, ← card_eq_sum_ones, cell a ha]
        simp
      _ = _ := by simp [Nat.mul_comm]
  let P (z : ℕ) := (W z ×ˢ W z).filter (fun p => p.1 < p.2)
  let T := Z.sigma P
  let U := D.sigma (fun d => range (r-d))
  let label (x : Σ _ : ℕ, ℕ × ℕ) : Σ _ : ℕ, ℕ := ⟨x.2.2-x.2.1, x.1-x.2.2⟩
  have hpair : T.card ≤ U.card := by
    apply card_le_card_of_injOn label
    · rintro ⟨z,a,b⟩ hx
      simp only [T, mem_coe, mem_sigma, P, W, mem_filter, mem_product] at hx
      obtain ⟨_, ⟨⟨ha,haz,hza⟩,⟨hb,hbz,_⟩⟩,hab⟩ := hx
      exact mem_sigma.mpr ⟨hD a ha b hb hab (by omega), mem_range.mpr (by change z-b < r-(b-a); omega)⟩
    · rintro ⟨z,a,b⟩ hx ⟨w,c,e⟩ hy heq
      simp only [T, mem_coe, mem_sigma, P, W, mem_filter, mem_product] at hx hy
      obtain ⟨_, ⟨⟨ha,haz,_⟩,⟨hb,hbz,_⟩⟩,hab⟩ := hx
      obtain ⟨_, ⟨⟨hc,hcw,_⟩,⟨he,hew,_⟩⟩,hce⟩ := hy
      have hd : b-a = e-c := congrArg Sigma.fst heq
      have hs : z-b = w-e := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) heq
      have hadd : b+c = e+a := by omega
      rcases hS b hb e he c hc a ha hadd with ⟨rfl,rfl⟩ | ⟨h,_⟩
      · have : z=w := by omega
        subst w
        rfl
      · omega
  have hc : (∑ z ∈ Z, (W z).card.choose 2) ≤ ∑ d ∈ D, (r-d) := by
    simpa [T,U,P,card_sigma,card_product_filter_lt] using hpair
  have nsq (n : ℕ) : n^2 = n + 2 * n.choose 2 := by
    cases n with
    | zero => decide
    | succ k =>
      have h := Nat.choose_succ_right_eq (k+1) 1
      simp only [Nat.choose_one_right, Nat.add_one_sub_one] at h
      nlinarith
  have hsq : (∑ z ∈ Z, (W z).card ^ 2) ≤ r * E.card + 2 * ∑ d ∈ D, (r-d) := by
    simp_rw [nsq]
    rw [sum_add_distrib, ← mul_sum, hcount]
    omega
  have hcs := sum_mul_sq_le_sq_mul_sq Z (fun _ => (1 : ℕ)) (fun z => (W z).card)
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, hcount] at hcs
  have hZ : Z.card = L+r-1 := by simp [Z]
  rw [hZ] at hcs
  exact hcs.trans (Nat.mul_le_mul_left _ hsq)

end CanonicalInput

/- # A common triangular gap budget for disjoint marked progressions

The one-block input is the canonical CanonicalInput.annulus_population_reserve.
The dyadic specialization uses the actual consecutive endpoint counts. -/

namespace W96PeakBudget

open Finset
open scoped Classical

/-- Disjoint families of positive labels share the triangular budget. -/
theorem gap_families_budget {ι : Type*} (I : Finset ι) (D : ι → Finset ℕ) (h : ℕ)
    (pos : ∀ i ∈ I, ∀ d ∈ D i, 0 < d)
    (unique : ∀ i ∈ I, ∀ j ∈ I, ∀ d ∈ D i, d ∈ D j → i = j) :
    (∑ i ∈ I, ∑ d ∈ D i, (h-d)) ≤ h.choose 2 := by
  classical
  let U := I.sigma (fun i => (D i).sigma (fun d => range (h-d)))
  let V := ((range h) ×ˢ (range h)).filter (fun p => p.1 < p.2)
  let encode (x : Σ _ : ι, Σ _ : ℕ, ℕ) : ℕ × ℕ := (x.2.2, x.2.2 + x.2.1)
  have cap : U.card ≤ V.card := by
    apply card_le_card_of_injOn encode
    · rintro ⟨i,d,z⟩ hx
      simp only [U, mem_coe, mem_sigma, mem_range] at hx
      obtain ⟨hi,hd,hz⟩ := hx
      have hp := pos i hi d hd
      simp only [V, encode, mem_coe, mem_filter, mem_product, mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨i,d,z⟩ hx ⟨j,e,t⟩ hy eqn
      simp only [U, mem_coe, mem_sigma, mem_range] at hx hy
      change (z,z+d) = (t,t+e) at eqn
      obtain ⟨rfl,he⟩ := Prod.mk.inj eqn
      have : d = e := by omega
      subst e
      obtain rfl := unique i hx.1 j hy.1 d hx.2.1 hy.2.1
      rfl
  simpa [U, V, card_sigma, card_product_filter_lt] using cap

/-- Each block consists of the marks base i + q*x with x in E i.
An integer denominator C supports exact inverse-width weights. -/
theorem progression_population_budget {ι : Type*} (I : Finset ι) (A : Set ℕ)
    (sid : IsSidon A) (E : ι → Finset ℕ) (base u width weight : ι → ℕ)
    (q h C : ℕ) (hq : 0 < q) (hh : 0 < h)
    (inside : ∀ i ∈ I, ∀ x ∈ E i, u i ≤ x ∧ x < u i + width i)
    (marks : ∀ i ∈ I, ∀ x ∈ E i, base i + q*x ∈ A)
    (apart : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ E i, ∀ y ∈ E j,
      base i + q*x = base j + q*y → i = j)
    (weights : ∀ i ∈ I, weight i * (width i + h - 1) ≤ C) :
    (∑ i ∈ I, weight i * (h * (E i).card)^2) ≤
      C * (h * (∑ i ∈ I, (E i).card) + 2 * h.choose 2) := by
  classical
  let D (i : ι) := (Ico 1 h).filter
    (fun d => ∃ x ∈ E i, ∃ y ∈ E i, x < y ∧ y-x = d)
  have gap (i : ι) {d : ℕ} (hd : d ∈ D i) :
      ∃ x ∈ E i, ∃ y ∈ E i, x < y ∧ y-x = d := (mem_filter.mp hd).2
  have pos : ∀ i ∈ I, ∀ d ∈ D i, 0 < d := by
    intro i _ d hd
    exact (mem_Ico.mp (mem_filter.mp hd).1).1
  have unique : ∀ i ∈ I, ∀ j ∈ I, ∀ d ∈ D i, d ∈ D j → i = j := by
    intro i hi j hj d hdi hdj
    obtain ⟨a,ha,b,hb,hab,hd⟩ := gap i hdi
    obtain ⟨x,hx,y,hy,hxy,he⟩ := gap j hdj
    have same : b + x = y + a := by omega
    have mulsame := congrArg (q * ·) same
    simp only [Nat.mul_add] at mulsame
    have pairs : (base i + q*b) + (base j + q*x) =
        (base j + q*y) + (base i + q*a) := by omega
    rcases sid _ (marks i hi b hb) _ (marks j hj y hy)
        _ (marks j hj x hx) _ (marks i hi a ha) pairs with hpair | hpair
    · exact apart i hi j hj b hb y hy hpair.1
    · have larger := Nat.mul_lt_mul_of_pos_left hab hq
      have impossible := hpair.1
      omega
  have localSid (i : ι) (hi : i ∈ I) : IsSidon (E i : Set ℕ) := by
    intro a ha b hb c hc d hd eqn
    have scaled := congrArg (q * ·) eqn
    simp only [Nat.mul_add] at scaled
    have eqn' : (base i + q*a) + (base i + q*c) =
        (base i + q*b) + (base i + q*d) := by omega
    have inj {x y : ℕ} (eq : base i + q*x = base i + q*y) : x = y :=
      Nat.eq_of_mul_eq_mul_left hq (by omega)
    rcases sid _ (marks i hi a ha) _ (marks i hi b hb)
        _ (marks i hi c hc) _ (marks i hi d hd) eqn' with hpair | hpair
    · exact Or.inl ⟨inj hpair.1, inj hpair.2⟩
    · exact Or.inr ⟨inj hpair.1, inj hpair.2⟩
  let reserve (i : ι) := ∑ d ∈ D i, (h-d)
  have fit (i : ι) (hi : i ∈ I) : weight i * (h * (E i).card)^2 ≤
      C * (h * (E i).card + 2 * reserve i) := by
    have pop := CanonicalInput.annulus_population_reserve (E i) (D i)
      (u i) (width i) h hh (inside i hi) (localSid i hi) (by
        intro a ha b hb hab small
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, small⟩,a,ha,b,hb,hab,rfl⟩)
    calc
      _ ≤ weight i * ((width i + h - 1) *
          (h * (E i).card + 2 * reserve i)) := Nat.mul_le_mul_left _ pop
      _ = (weight i * (width i + h - 1)) *
          (h * (E i).card + 2 * reserve i) := (Nat.mul_assoc ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (weights i hi)
  have tot : (∑ i ∈ I, reserve i) ≤ h.choose 2 := gap_families_budget I D h pos unique
  calc
    _ ≤ ∑ i ∈ I, C * (h * (E i).card + 2 * reserve i) := sum_le_sum fit
    _ = C * (h * (∑ i ∈ I, (E i).card) + 2 * ∑ i ∈ I, reserve i) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ tot) _)

/-- Consecutive cumulative counts give the exact populations of disjoint
shells. An arbitrary selection of shell indices can be charged. -/
theorem cutoff_population_budget (S : Finset ℕ) (sid : IsSidon (S : Set ℕ))
    (I : Finset ℕ) (cut weight : ℕ → ℕ) (inc : StrictMono cut)
    (h C : ℕ) (hh : 0 < h)
    (weights : ∀ i ∈ I, weight i * (cut (i+1)-cut i + h-1) ≤ C) :
    let count := fun x => (S.filter (· ≤ x)).card
    (∑ i ∈ I, weight i * (h * (count (cut (i+1)) - count (cut i)))^2) ≤
      C * (h * (∑ i ∈ I, (count (cut (i+1)) - count (cut i))) + 2 * h.choose 2) := by
  classical
  let E (i : ℕ) := S.filter (fun x => cut i < x ∧ x ≤ cut (i+1))
  have diff (i : ℕ) : (E i).card =
      (S.filter (· ≤ cut (i+1))).card - (S.filter (· ≤ cut i)).card := by
    have sub : S.filter (· ≤ cut i) ⊆ S.filter (· ≤ cut (i+1)) := by
      intro x hx
      obtain ⟨hx, hle⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx, hle.trans (inc (Nat.lt_succ_self i)).le⟩
    have sets : E i = (S.filter (· ≤ cut (i+1))) \ (S.filter (· ≤ cut i)) := by
      ext x
      by_cases hx : x ∈ S <;> simp [E, hx, and_comm]
    rw [sets, card_sdiff_of_subset sub]
  have inside (i : ℕ) (_ : i ∈ I) (x : ℕ) (hx : x ∈ E i) :
      cut i+1 ≤ x ∧ x < (cut i+1)+(cut (i+1)-cut i) := by
    obtain ⟨_, low, high⟩ := mem_filter.mp hx
    omega
  have marks (i : ℕ) (_ : i ∈ I) (x : ℕ) (hx : x ∈ E i) : 0+1*x ∈ (S : Set ℕ) := by
    simpa using (mem_filter.mp hx).1
  have apart (i : ℕ) (_ : i ∈ I) (j : ℕ) (_ : j ∈ I)
      (x : ℕ) (hx : x ∈ E i) (y : ℕ) (hy : y ∈ E j)
      (eqn : 0+1*x=0+1*y) : i=j := by
    obtain ⟨_, xlow, xhigh⟩ := mem_filter.mp hx
    obtain ⟨_, ylow, yhigh⟩ := mem_filter.mp hy
    have xy : x=y := by simpa using eqn
    rcases lt_trichotomy i j with hij | hij | hij
    · have := inc.monotone (show i+1 ≤ j by omega)
      omega
    · exact hij
    · have := inc.monotone (show j+1 ≤ i by omega)
      omega
  have result := progression_population_budget I (S : Set ℕ) sid E (fun _ => 0)
    (fun i => cut i+1) (fun i => cut (i+1)-cut i) weight 1 h C
    (by decide) hh inside marks apart weights
  simpa only [diff] using result

end W96PeakBudget

namespace W96PeakHardy

open Finset

/-- The geometrically weighted sum of the first k positive-index squares. -/
def mass (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 4 * mass f k + f (k+1)^2

theorem mass_eq_sum (f : ℕ → ℕ) (k : ℕ) :
    mass f k = ∑ i ∈ range k, 4^(k-(i+1)) * f (i+1)^2 := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    rw [mass, ih, mul_sum, sum_range_succ]
    simp only [Nat.sub_self, pow_zero, one_mul]
    apply congrArg (· + f (k+1)^2)
    apply sum_congr rfl
    intro i hi
    have e : (k+1)-(i+1) = (k-(i+1))+1 := by
      have := mem_range.mp hi
      omega
    rw [e, pow_succ]
    ring

end W96PeakHardy

namespace W96PeakQuad

open Finset W96PeakBudget W96PeakHardy

def count (S : Finset ℕ) (x : ℕ) : ℕ := (S.filter (· ≤ x)).card

theorem count_mono (S : Finset ℕ) : Monotone (count S) := by
  intro x y hxy
  apply card_le_card
  intro z hz
  obtain ⟨hz,hle⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,hle.trans hxy⟩

theorem count_zero {S : Finset ℕ} (pos : 0 ∉ S) : count S 0=0 := by
  unfold count
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro a ha hle
  have : a=0 := by omega
  exact pos (this ▸ ha)

theorem count_sq {S : Finset ℕ} (sid : IsSidon (S : Set ℕ)) (pos : 0 ∉ S)
    {x : ℕ} (hx : 0<x) : count S x ^ 2 ≤ 4*x := by
  classical
  have eqn (dec : DecidablePred (fun a : ℕ => a ∈ (S : Set ℕ))) :
      (@Finset.filter ℕ (fun a => a ∈ (S : Set ℕ)) dec (Icc 1 x)).card = count S x := by
    unfold count
    apply congrArg Finset.card
    ext a
    simp only [mem_filter, mem_Icc, mem_coe]
    constructor
    · rintro ⟨⟨_,hi⟩,ha⟩
      exact ⟨ha,hi⟩
    · rintro ⟨ha,hi⟩
      have ne : a ≠ 0 := fun e => pos (e ▸ ha)
      exact ⟨⟨by omega,hi⟩,ha⟩
  have bound := CanonicalInput.sidonCount_mul_pred_le sid x
  simp only [eqn] at bound
  rcases lt_or_ge (count S x) 2 with h | h
  · calc
      count S x ^ 2 ≤ (1:ℕ)^2 := Nat.pow_le_pow_left (by omega) 2
      _ = 1 := rfl
      _ ≤ 4*x := by omega
  · have small : count S x ≤ 2 * (count S x-1) := by omega
    have twice := Nat.mul_le_mul_left (count S x) small
    nlinarith only [bound,twice]

def quadCut (H : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => H*4^k

theorem quadCut_strictMono {H : ℕ} (hH : 0<H) : StrictMono (quadCut H) := by
  apply strictMono_nat_of_lt_succ
  intro k
  cases k with
  | zero => simpa [quadCut] using hH
  | succ k =>
    simp only [quadCut, pow_succ]
    have : 0 < H*4^k := by positivity
    nlinarith only [this]

def increment (S : Finset ℕ) (H k : ℕ) := count S (H*4^k) - count S (H*4^(k-1))

private theorem step_mono (S : Finset ℕ) (H k : ℕ) : count S (H*4^k) ≤ count S (H*4^(k+1)) := by
  apply count_mono
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem increments_sum (S : Finset ℕ) (H K : ℕ) :
    (∑ i ∈ range K, increment S H (i+1)) + count S H = count S (H*4^K) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have last : increment S H (k+1) = count S (H*4^(k+1)) - count S (H*4^k) := by
      simp only [increment, Nat.add_one_sub_one]
    rw [sum_range_succ,last]
    have he := step_mono S H k
    omega

private theorem pair_bound (h : ℕ) : 2*h.choose 2 ≤ h^2 := by
  cases h with
  | zero => decide
  | succ k =>
    have he := Nat.choose_succ_right_eq (k+1) 1
    simp only [Nat.choose_one_right, Nat.add_one_sub_one] at he
    nlinarith [Nat.zero_le k]

/-- An exact division-free integer version of the triangular budget, with
weights in powers of four and the peak contributing its own square. -/
theorem capacity {S : Finset ℕ} (sid : IsSidon (S : Set ℕ)) (pos : 0 ∉ S)
    {H h : ℕ} (hH : 0<H) (hh : 0<h) (K : ℕ) :
    h^2 * (4^K * (count S H)^2 + mass (increment S H) K) ≤
      (4^K*(H+h)) * (h * count S (H*4^K) + h^2) := by
  let cut := quadCut H
  let w (i : ℕ) := 4^(K-i)
  have bound (i : ℕ) (hi : i ∈ range (K+1)) :
      w i*(cut (i+1)-cut i + h-1) ≤ (4^K)*(H+h) := by
    have max : i≤K := by have := mem_range.mp hi; omega
    have hw : w i ≤ 4^K := Nat.pow_le_pow_right (by decide) (Nat.sub_le K i)
    have prod : w i * 4^i = 4^K := by
      change (4:ℕ)^(K-i) * 4^i = 4^K
      rw [←pow_add,Nat.sub_add_cancel max]
    have width : cut (i+1)-cut i + h-1 ≤ H*4^i+h := by
      change H*4^i-quadCut H i + h-1 ≤ _
      omega
    calc
      _ ≤ w i*(H*4^i+h) := Nat.mul_le_mul_left _ width
      _ = H*(w i*4^i)+w i*h := by ring
      _ ≤ H*4^K+4^K*h := by rw [prod]; gcongr
      _ = _ := by ring
  let g (i : ℕ) := count S (cut (i+1)) - count S (cut i)
  have g0 : g 0 = count S H := by simp [g,cut,quadCut,count_zero pos]
  have gs (i : ℕ) : g (i+1) = increment S H (i+1) := by
    simp [g,increment,cut,quadCut]
  have total : (∑ i ∈ range (K+1), g i) = count S (H*4^K) := by
    rw [sum_range_succ',g0]
    simpa only [gs] using increments_sum S H K
  have energy : (∑ i ∈ range (K+1), w i*(h*g i)^2) =
      h^2*(4^K*(count S H)^2+mass (increment S H) K) := by
    rw [sum_range_succ',g0,mass_eq_sum, Nat.mul_add, mul_sum]
    simp only [w, Nat.sub_zero, gs, mul_pow]
    rw [add_comm]
    congr 1
    · ring
    · apply sum_congr rfl
      intro i hi
      ring
  have raw := cutoff_population_budget S sid (range (K+1)) cut w
    (quadCut_strictMono hH) h (4^K*(H+h)) hh bound
  change (∑ i ∈ range (K+1), w i*(h*g i)^2) ≤
    (4^K*(H+h))*(h*(∑ i ∈ range (K+1), g i)+2*h.choose 2) at raw
  rw [energy,total] at raw
  exact raw.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (pair_bound h) _))

end W96PeakQuad

namespace W96PeakEndpointCounts

open Finset
open scoped Classical

noncomputable section

def marks (A : Set ℕ) (X : ℕ) : Finset ℕ :=
  (range (X+1)).filter (· ∈ A)

theorem mem_marks {A : Set ℕ} {X x : ℕ} :
    x∈marks A X ↔ x∈A ∧ x≤X := by
  simp [marks, and_comm]

def pairs (A : Set ℕ) (X N : ℕ) : Finset (ℕ × ℕ) :=
  (marks A X ×ˢ marks A (N+X)).filter (fun p => p.1<p.2 ∧ p.2≤p.1+N)

def observed (A : Set ℕ) (X N : ℕ) : Finset ℕ :=
  (pairs A X N).image (fun p => p.2-p.1)

theorem mem_pairs {A : Set ℕ} {X N x y : ℕ} :
    (x,y)∈pairs A X N ↔ x∈A ∧ x≤X ∧ y∈A ∧ x<y ∧ y≤x+N := by
  simp only [pairs,mem_filter,mem_product,mem_marks]
  constructor
  · rintro ⟨⟨⟨hx,hX⟩,hy,_⟩,lt,le⟩
    exact ⟨hx,hX,hy,lt,le⟩
  · rintro ⟨hx,hX,hy,lt,le⟩
    exact ⟨⟨⟨hx,hX⟩,hy,by omega⟩,lt,le⟩

/-- Membership describes a positive represented gap through N, with a lower
mark at most X. It does not require Sidonicity. -/
theorem mem_observed {A : Set ℕ} {X N d : ℕ} :
    d∈observed A X N ↔ 0<d ∧ d≤N ∧ ∃ x∈A, x≤X ∧ x+d∈A := by
  constructor
  · intro hd
    obtain ⟨⟨x,y⟩,hp,eq⟩ := mem_image.mp hd
    obtain ⟨hx,hX,hy,lt,le⟩ := mem_pairs.mp hp
    change y-x=d at eq
    exact ⟨by omega,by omega,x,hx,hX,by rwa [show x+d=y by omega]⟩
  · rintro ⟨pos,le,x,hx,hX,hy⟩
    exact mem_image.mpr ⟨(x,x+d),mem_pairs.mpr ⟨hx,hX,hy,by omega,by omega⟩,by simp⟩

theorem marks_mono (A : Set ℕ) : Monotone (marks A) := by
  intro X N h x hx
  obtain ⟨ha,le⟩ := mem_marks.mp hx
  exact mem_marks.mpr ⟨ha,le.trans h⟩

private theorem rectangle_subset (A : Set ℕ) (X N : ℕ) :
    marks A X ×ˢ (marks A N \ marks A X) ⊆ pairs A X N := by
  rintro ⟨x,y⟩ hp
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  obtain ⟨full,out⟩ := mem_sdiff.mp hy
  obtain ⟨xa,xle⟩ := mem_marks.mp hx
  obtain ⟨ya,yle⟩ := mem_marks.mp full
  have high : X<y := by
    by_contra! h
    exact out (mem_marks.mpr ⟨ya,h⟩)
  exact mem_pairs.mpr ⟨xa,xle,ya,by omega,by omega⟩

/-- The number of positive integer q for which q²(x+1) is at most N. -/
def weight (N x : ℕ) : ℕ := Nat.sqrt (N/(x+1))

/-- A finite weighted sum over oriented pairs, available for imperfect rulers. -/
def weighted (A : Set ℕ) (N : ℕ) : ℕ :=
  ∑ p ∈ pairs A N N, weight N p.1

private theorem rectangle_sum (U V : Finset ℕ) (f : ℕ → ℕ) :
    (∑ p ∈ U ×ˢ V, f p.1)=V.card*(∑ x ∈ U, f x) := by
  rw [Finset.sum_product]
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_sum]

theorem weighted_sandwich {A : Set ℕ} {X N : ℕ} (hXN : X≤N) :
    ((marks A N).card-(marks A X).card)*(∑ x ∈ marks A X, weight N x) ≤ weighted A N ∧
    weighted A N ≤ (marks A (N+N)).card*(∑ x ∈ marks A N, weight N x) := by
  have incl : pairs A X N ⊆ pairs A N N := by
    rintro ⟨x,y⟩ hp
    obtain ⟨ha,lo,hb,lt,hi⟩ := mem_pairs.mp hp
    exact mem_pairs.mpr ⟨ha,lo.trans hXN,hb,lt,hi⟩
  constructor
  · have lo := sum_le_sum_of_subset_of_nonneg ((rectangle_subset A X N).trans incl)
      (f:= fun p : ℕ × ℕ => weight N p.1) (by intros; positivity)
    simpa only [rectangle_sum,card_sdiff_of_subset (marks_mono A hXN),weighted] using lo
  · have sub : pairs A N N ⊆ marks A N ×ˢ marks A (N+N) := by
      intro p hp
      simp only [pairs, mem_filter] at hp
      exact hp.1
    have up := sum_le_sum_of_subset_of_nonneg sub
      (f := fun p : ℕ × ℕ => weight N p.1) (by intros; positivity)
    simpa only [weighted,rectangle_sum] using up

theorem weighted_mono (A : Set ℕ) : Monotone (weighted A) := by
  intro M N le
  have inc : pairs A M M ⊆ pairs A N N := by
    rintro ⟨x,y⟩ hp
    obtain ⟨ha,lo,hb,lt,hi⟩ := mem_pairs.mp hp
    exact mem_pairs.mpr ⟨ha,lo.trans le,hb,lt,by omega⟩
  exact (sum_le_sum (s:=pairs A M M) (fun p _ =>
      show weight M p.1≤weight N p.1 from
        Nat.sqrt_le_sqrt (Nat.div_le_div_right le))).trans
    (sum_le_sum_of_subset_of_nonneg inc (by intros; positivity))

end

end W96PeakEndpointCounts

namespace W96PeakEndpointCounts

open Finset

private theorem endpoint_pow_sum (b k : ℕ) :
    (∑ i ∈ range k, (2 : ℕ)^(b+i)) ≤ 2^(b+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.add_succ, pow_succ]
    omega

private theorem endpoint_layer_cap (b W k : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (ok : ∀ i ∈ range k, P i → 2^(b+i+1) ≤ W) :
    (∑ i ∈ range k, if P i then (2 : ℕ)^(b+i) else 0) ≤ W := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    by_cases hp : P k
    · rw [if_pos hp]
      have point (i : ℕ) : (if P i then (2 : ℕ)^(b+i) else 0) ≤ 2^(b+i) := by
        split
        · exact le_rfl
        · exact Nat.zero_le _
      have prev : (∑ i ∈ range k, if P i then (2 : ℕ)^(b+i) else 0) ≤ 2^(b+k) :=
        (sum_le_sum (fun i _ => point i)).trans (endpoint_pow_sum b k)
      have top := ok k (mem_range.mpr (by omega)) hp
      rw [pow_succ] at top
      omega
    · rw [if_neg hp, add_zero]
      exact ih (fun i hi => ok i (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi))))

private theorem endpoint_square_root {a b : ℕ} (h : a^2 ≤ b^2) : a ≤ b := by
  exact Nat.le_of_not_lt (fun bad =>
    Nat.not_lt_of_ge h (Nat.pow_lt_pow_left bad (by decide : 2 ≠ 0)))

private theorem endpoint_power_growth (k : ℕ) : 16*k ≤ 2^(4*k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases h : k=0
    · subst k
      decide
    · rw [show 4*(k+1)=4*k+4 by omega, pow_add]
      norm_num only [Nat.reducePow]
      omega

private theorem endpoint_weight_layer {k i x : ℕ} (hi : i < k)
    (hx : x ≤ 2^(2*(2*k-i))) :
    2^(6*k+i+1) ≤ weight (2^(16*k+4)) x := by
  apply Nat.le_sqrt'.mpr
  apply (Nat.le_div_iff_mul_le (by omega : 0 < x+1)).mpr
  have hp : 0 < (2 : ℕ)^(2*(2*k-i)) := by positivity
  have bound : x+1 ≤ 2^(2*(2*k-i)+1) := by rw [pow_succ]; omega
  calc
    (2^(6*k+i+1))^2 * (x+1) ≤ (2^(6*k+i+1))^2 * 2^(2*(2*k-i)+1) :=
      Nat.mul_le_mul_left _ bound
    _ = 2^((6*k+i+1)*2+(2*(2*k-i)+1)) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2^(16*k+4) := Nat.pow_le_pow_right (by decide) (by omega)

private theorem endpoint_all_layers (A : Set ℕ) (k : ℕ) :
    (∑ i ∈ range k, 2^(6*k+i) * (marks A (2^(2*(2*k-i)))).card) ≤
      ∑ x ∈ marks A (2^(4*k)), weight (2^(16*k+4)) x := by
  classical
  let E := marks A (2^(4*k))
  let B := fun i => marks A (2^(2*(2*k-i)))
  let v (i x : ℕ) := if x ∈ B i then (2 : ℕ)^(6*k+i) else 0
  have row (i : ℕ) : (∑ x ∈ E, v i x) = 2^(6*k+i)*(B i).card := by
    have sub : B i ⊆ E := marks_mono A (Nat.pow_le_pow_right (by decide) (by omega))
    have filt : E.filter (· ∈ B i) = B i := by
      ext x
      exact ⟨fun hx => (mem_filter.mp hx).2, fun hx => mem_filter.mpr ⟨sub hx,hx⟩⟩
    calc
      _ = ∑ x ∈ E.filter (· ∈ B i), (2 : ℕ)^(6*k+i) := by rw [sum_filter]
      _ = _ := by rw [filt]; simp [Nat.mul_comm]
  calc
    _ = ∑ i ∈ range k, ∑ x ∈ E, v i x := sum_congr rfl (fun i _ => (row i).symm)
    _ = ∑ x ∈ E, ∑ i ∈ range k, v i x := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      apply endpoint_layer_cap (6*k) (weight (2^(16*k+4)) x) k (fun i => x ∈ B i)
      intro i hi hx
      exact endpoint_weight_layer (mem_range.mp hi) (mem_marks.mp hx).2

private theorem endpoint_tail_half (A : Set ℕ) {d k : ℕ} (hk : 0 < k) (hd : d ≤ k)
    (dense : 2^(16*k) ≤ d*(16*k)*(marks A (2^(16*k))).card^2) :
    2*(marks A (2^(4*k))).card ≤ (marks A (2^(16*k))).card := by
  classical
  let V : ℕ := 2^(4*k)
  let M := (marks A (2^(16*k))).card
  have pop : (marks A V).card ≤ V+1 := by
    calc
      (marks A V).card ≤ (range (V+1)).card := by
        apply card_le_card
        intro x hx
        exact mem_range.mpr (Nat.lt_succ_of_le (mem_marks.mp hx).2)
      _ = V+1 := card_range _
  have scale := endpoint_power_growth k
  change 16*k ≤ V at scale
  have hv : 0 < V := by dsimp [V]; positivity
  have root : V^2 ≤ 4*k*M := by
    apply endpoint_square_root
    calc
      (V^2)^2 = 2^(16*k) := by dsimp [V]; rw [← pow_mul, ← pow_mul]; congr 1; omega
      _ ≤ d*(16*k)*M^2 := dense
      _ = d*((16*k)*M^2) := by ring
      _ ≤ k*((16*k)*M^2) := Nat.mul_le_mul_right _ hd
      _ = (4*k*M)^2 := by ring
  change 2*(marks A V).card ≤ M
  by_contra! bad
  have small : M ≤ 3*V := by omega
  have contrad : 4*k*M < V^2 := calc
    _ ≤ 4*k*(3*V) := Nat.mul_le_mul_left _ small
    _ = (12*k)*V := by ring
    _ < V*V := Nat.mul_lt_mul_of_pos_right (by omega) hv
    _ = V^2 := by ring
  omega

/-- One explicit power-of-two estimate. All constants are independent of the set. -/
theorem weighted_dyadic_lower (A : Set ℕ) {d J k : ℕ}
    (dense : ∀ j ≥ J, 2^j ≤ d*j*(marks A (2^j)).card^2)
    (hk : 0 < k) (hd : d ≤ k) (hJ : J ≤ k) :
    2^(16*k+4) ≤ 512*d*weighted A (2^(16*k+4)) := by
  classical
  let C (j : ℕ) := (marks A (2^j)).card
  let M := C (16*k)
  let N : ℕ := 2^(16*k+4)
  let f (i : ℕ) := 2^(6*k+i)*C (2*(2*k-i))
  have big : 2^(16*k) ≤ d*(16*k)*M^2 := dense (16*k) (by omega)
  have one (i : ℕ) (hi : i ∈ range k) :
      2^(16*k) ≤ 16*d*k*M*f i := by
    have hik := mem_range.mp hi
    let u := 2*k-i
    have ulo : k ≤ u := by dsimp [u]; omega
    have uhi : u ≤ 2*k := Nat.sub_le _ _
    have little : 2^(2*u) ≤ 16*d*k*(C (2*u))^2 := calc
      _ ≤ d*(2*u)*(C (2*u))^2 := dense (2*u) (by omega)
      _ ≤ d*(16*k)*(C (2*u))^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
    have root : 2^(8*k+u) ≤ 16*d*k*M*C (2*u) := by
      apply endpoint_square_root
      calc
        (2^(8*k+u))^2 = 2^(16*k)*2^(2*u) := by rw [← pow_mul, ← pow_add]; congr 1; omega
        _ ≤ (d*(16*k)*M^2)*(16*d*k*(C (2*u))^2) := Nat.mul_le_mul big little
        _ = _ := by ring
    calc
      _ = 2^(8*k+u)*2^(6*k+i) := by rw [← pow_add]; congr 1; dsimp [u]; omega
      _ ≤ (16*d*k*M*C (2*u))*2^(6*k+i) := Nat.mul_le_mul_right _ root
      _ = _ := by dsimp [f,u]; ring
  have summed := sum_le_sum one
  simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum] at summed
  have half := endpoint_tail_half A hk hd big
  have upto : C (16*k) ≤ (marks A N).card := card_le_card
    (marks_mono A (Nat.pow_le_pow_right (by decide) (by omega)))
  change 2*C (4*k) ≤ M at half
  let late := (marks A N).card - C (4*k)
  have rem : M ≤ 2*late := by
    change M ≤ 2*((marks A N).card-C (4*k))
    change M ≤ (marks A N).card at upto
    omega
  have b := (weighted_sandwich (A:=A) (X:=2^(4*k)) (N:=N)
    (Nat.pow_le_pow_right (by decide) (by omega))).1
  have payments : M*(∑ i ∈ range k, f i) ≤ 2*weighted A N := calc
    _ ≤ (2*late)*(∑ x ∈ marks A (2^(4*k)), weight N x) :=
      Nat.mul_le_mul rem (endpoint_all_layers A k)
    _ = 2*(late*(∑ x ∈ marks A (2^(4*k)), weight N x)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 b
  have scaled : k * 2^(16*k) ≤ k * (32*d*weighted A N) := calc
    _ ≤ 16*d*k*M*(∑ i ∈ range k, f i) := summed
    _ = (16*d*k)*(M*(∑ i ∈ range k, f i)) := by ring
    _ ≤ (16*d*k)*(2*weighted A N) := Nat.mul_le_mul_left _ payments
    _ = _ := by ring
  have cut := Nat.le_of_mul_le_mul_left scaled hk
  calc
    2^(16*k+4) = 16 * 2^(16*k) := by norm_num [pow_add,Nat.mul_comm]
    _ ≤ 16*(32*d*weighted A N) := Nat.mul_le_mul_left 16 cut
    _ = _ := by ring

/-- A single lower bound works at every sufficiently large integer horizon. -/
theorem weighted_eventual_lower (A : Set ℕ) {d J : ℕ}
    (dense : ∀ j ≥ J, 2^j ≤ d*j*(marks A (2^j)).card^2) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, N ≤ 33554432*d*weighted A N := by
  let K := max 1 (max d J)
  refine ⟨2^(16*K+4), ?_⟩
  intro N hN
  let t := Nat.log 2 N
  let k := (t-4)/16
  have ht : 16*K+4 ≤ t := Nat.le_log_of_pow_le (by decide) hN
  have hp : 0 < N := (by positivity : 0 < (2 : ℕ)^(16*K+4)).trans_le hN
  have tlo : 2^t ≤ N := Nat.pow_log_le_self 2 hp.ne'
  have thi : N < 2^(t+1) := Nat.lt_pow_succ_log_self (by decide) N
  have hk : K ≤ k := by dsimp [k]; omega
  have fit : 16*k+4 ≤ t := by dsimp [k]; omega
  have top : t+1 ≤ (16*k+4)+16 := by dsimp [k]; omega
  have k1 : 1 ≤ K := le_max_left _ _
  have kd : d ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have kJ : J ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have inc : 2^(16*k+4) ≤ N := (Nat.pow_le_pow_right (by decide) fit).trans tlo
  have base := weighted_dyadic_lower A dense (lt_of_lt_of_le (by omega : 0<K) hk)
    (kd.trans hk) (kJ.trans hk)
  calc
    N ≤ 2^((16*k+4)+16) := thi.le.trans (Nat.pow_le_pow_right (by decide) top)
    _ = 2^(16*k+4)*65536 := by norm_num [pow_add]
    _ ≤ (512*d*weighted A (2^(16*k+4)))*65536 := Nat.mul_le_mul_right _ base
    _ ≤ (512*d*weighted A N)*65536 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (weighted_mono A inc))
    _ = _ := by ring

end W96PeakEndpointCounts

namespace W96PeakEndpointUpper

open Finset W96PeakQuad W96PeakHardy W96PeakEndpointCounts

private theorem two_sq (i : ℕ) : ((2:ℕ)^i)^2=4^i := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl

def shell (S : Finset ℕ) (i : ℕ) := count S (4^(i+1))-count S (4^i)

def band (S : Finset ℕ) (a k : ℕ) :=
  ∑ i ∈ range k, 2^(k-(i+1))*shell S (a+i)

theorem band_add (S : Finset ℕ) (a n k : ℕ) :
    band S a (n+k)=2^k*band S a n+band S (a+n) k := by
  unfold band
  rw [sum_range_add,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have lt := mem_range.mp hi
    rw [show n+k-(i+1)=k+(n-(i+1)) by omega,pow_add]
    ring
  · apply sum_congr rfl
    intro i _
    rw [show n+k-(n+i+1)=k-(i+1) by omega,add_assoc]

/-- The upper half in the logarithm of the physical cutoff has bounded
squared shell mass. This is the only Sidon input to the doubling argument. -/
theorem band_square {S : Finset ℕ} (sid : IsSidon (S : Set ℕ)) (pos : 0∉S) (n : ℕ) :
    (band S n n)^2 ≤ 6*n*(4^n)^2 := by
  let H : ℕ := 4^n
  have hH : 0<H := by dsimp [H]; positivity
  have p := count_sq sid pos (Nat.mul_pos hH hH)
  have bound : count S (H*H) ≤ 2*H := by
    by_contra! high
    have hl := Nat.pow_le_pow_left (show 2*H+1 ≤ count S (H*H) by omega) 2
    nlinarith only [p,hl,Nat.zero_le H]
  have cap := capacity sid pos hH hH n
  change H^2*(H*(count S H)^2+mass (increment S H) n) ≤
    H*(H+H)*(H*count S (H*H)+H^2) at cap
  have hs : mass (increment S H) n ≤ 6*H^2 := by
    refine Nat.le_of_mul_le_mul_left (c:=H^2) ?_ (by positivity)
    have up := Nat.mul_le_mul_left (2*H^3) bound
    nlinarith only [cap,up,Nat.zero_le (H^3*(count S H)^2)]
  have diff (i : ℕ) : shell S (n+i)=increment S H (i+1) := by
    simp only [shell,increment,H,Nat.add_one_sub_one]
    rw [show n+i+1=n+(i+1) by omega, pow_add (4 : ℕ) n (i+1), pow_add (4 : ℕ) n i]
  let f (i : ℕ) := 2^(n-(i+1))*shell S (n+i)
  have cs := sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℕ)) f
  have eq : (∑ i ∈ range n, f i^2)=mass (increment S H) n := by
    rw [mass_eq_sum]
    exact sum_congr rfl (fun i _ => by simp only [f,mul_pow,two_sq,diff])
  have c : (band S n n)^2 ≤ n*mass (increment S H) n := by
    change (∑ i ∈ range n, f i)^2 ≤ _
    simpa only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,Nat.cast_id,mul_one,eq] using cs
  exact c.trans (by simpa only [H, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using Nat.mul_le_mul_left n hs)

private theorem split_square (a b : ℕ) : 3*(a+b)^2≤4*a^2+12*b^2 := by
  zify
  nlinarith only [sq_nonneg ((a:ℤ)-3*b)]

private theorem powers_band {S : Finset ℕ} (sid : IsSidon (S:Set ℕ)) (pos : 0∉S) (e : ℕ) :
    let n:=2^e; (band S 0 n)^2 ≤ 64*n*4^n := by
  induction e with
  | zero =>
    have bound := count_sq sid pos (by decide : 0<4)
    have low : shell S 0≤count S 4 := by simp [shell]
    have sq := Nat.pow_le_pow_left low 2
    simp only [pow_zero,pow_one]
    simp only [band,sum_range_one,Nat.sub_self,pow_zero,one_mul,zero_add]
    omega
  | succ e ih =>
    let n : ℕ := 2^e
    change (band S 0 n)^2≤64*n*4^n at ih
    change (band S 0 (2^(e+1)))^2≤64*(2^(e+1))*4^(2^(e+1))
    rw [show 2^(e+1)=n+n by simp [n,pow_succ]; omega,
      band_add,zero_add,pow_add]
    have split := split_square (2^n*band S 0 n) (band S n n)
    rw [mul_pow,two_sq] at split
    have early := Nat.mul_le_mul_left (4^n) ih
    have late := band_square sid pos n
    nlinarith only [split,early,late]

/-- Every initial interval of shell indices has square-root growth after
division by 2^n. No power-of-two restriction is placed on n. -/
theorem prefix_band_square {S : Finset ℕ} (sid : IsSidon (S:Set ℕ)) (pos : 0∉S) (n : ℕ) :
    (band S 0 n)^2≤128*n*4^n := by
  by_cases hz : n=0
  · simp [hz,band]
  let e := Nat.log 2 n
  have first : 2^e≤n := Nat.pow_log_le_self 2 hz
  have last : n≤2^(e+1) := (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le last
  have upper : n+k≤2*n := by
    rw [←hk,pow_succ]; omega
  have big := powers_band sid pos (e+1)
  change (band S 0 (2^(e+1)))^2≤64*(2^(e+1))*4^(2^(e+1)) at big
  rw [hk,pow_add] at big
  have incl : 2^k*band S 0 n ≤ band S 0 (n+k) := by rw [band_add]; omega
  have scaled := Nat.pow_le_pow_left incl 2
  rw [mul_pow,two_sq] at scaled
  refine Nat.le_of_mul_le_mul_left (c:=4^k) ?_ (by positivity)
  have rhs := Nat.mul_le_mul_right (64*4^n*4^k) upper
  nlinarith only [big,scaled,rhs]


private theorem shell_weight {j k a : ℕ} (hj : j≤k) (ha : 4^j≤a+1) :
    weight (4^k) a ≤ 2^(k-j) := by
  have eq : (4:ℕ)^k=4^j*4^(k-j) := by rw [←pow_add,show j+(k-j)=k by omega]
  have q : 4^k/(a+1)≤4^(k-j) := Nat.div_le_of_le_mul
    (eq.le.trans (Nat.mul_le_mul_right _ ha))
  unfold weight
  rw [←two_sq (k-j)] at q
  exact (Nat.sqrt_le_sqrt q).trans (Nat.sqrt_eq' _).le

private theorem weight_sum_bound (S : Finset ℕ) (k : ℕ) :
    ∀ j≤k, (∑ x ∈ S.filter (·≤4^j), weight (4^k) x) ≤
      2^k*count S 1+2*2^(k-j)*band S 0 j := by
  intro j
  induction j with
  | zero =>
    intro _
    have h := sum_le_sum (s:=S.filter (·≤1)) (fun x _ =>
      shell_weight (k:=k) (j:=0) (a:=x) (by omega) (by simp))
    simpa only [Nat.sub_zero,pow_zero,band,sum_range_zero,mul_zero,add_zero,
      sum_const,nsmul_eq_mul,Nat.cast_id,count,zero_mul,mul_comm] using h
  | succ j ih =>
    intro hj
    let U := S.filter (·≤4^j)
    let V := S.filter (·≤4^(j+1))
    have uv : U⊆V := by
      intro x hx
      obtain ⟨hs,le⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hs,le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
    have high (x : ℕ) (hx : x∈V \ U) : 4^j≤x+1 := by
      obtain ⟨hv,hu⟩ := mem_sdiff.mp hx
      have hS := (mem_filter.mp hv).1
      have ne : ¬x≤4^j := fun h => hu (mem_filter.mpr ⟨hS,h⟩)
      omega
    have hsum := sum_le_sum (s:=V \ U) (fun x hx =>
      shell_weight (k:=k) (show j≤k by omega) (high x hx))
    have card : (V \ U).card=shell S j := card_sdiff_of_subset uv
    have tail : (∑ x ∈ V \ U, weight (4^k) x) ≤ 2^(k-j)*shell S j := by
      simpa only [sum_const,nsmul_eq_mul,card,Nat.cast_id,mul_comm] using hsum
    have prev := ih (by omega)
    have joined := add_le_add tail prev
    change _+(∑ x ∈ U, weight (4^k) x)≤_ at joined
    rw [sum_sdiff uv] at joined
    have band_succ : band S 0 (j+1)=2*band S 0 j+shell S j := by
      rw [band_add]
      simp [band]
    have pw : (2:ℕ)^(k-j)=2*2^(k-(j+1)) := by
      rw [←pow_succ',show k-(j+1)+1=k-j by omega]
    rw [band_succ]
    rw [pw] at joined
    change (∑ x ∈ V, weight (4^k) x) ≤ _
    nlinarith only [joined]

/-- All lower marks, including a possible zero, have total natural square-root
weight O(sqrt(n·4^n)). The statement is uniform over all finite Sidon sets. -/
theorem mark_weight_square {S : Finset ℕ} (sid : IsSidon (S:Set ℕ)) (n : ℕ) :
    (∑ x ∈ S.filter (·≤4^n), weight (4^n) x)^2 ≤ 1042*(n+1)*4^n := by
  classical
  let U := S.erase 0
  have us : IsSidon (U:Set ℕ) := by
    intro a ha b hb c hc d hd eq
    exact sid a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 c (mem_erase.mp hc).2 d (mem_erase.mp hd).2 eq
  have pos : 0∉U := by simp [U]
  have base := count_sq us pos (by decide : 0<1)
  have c1 : count U 1≤2 := by nlinarith only [base]
  have early := weight_sum_bound U n n le_rfl
  simp only [Nat.sub_self,pow_zero,mul_one] at early
  have rangeSum : (∑ x ∈ S.filter (·≤4^n), weight (4^n) x) ≤
      (∑ x ∈ U.filter (·≤4^n), weight (4^n) x)+2^n := by
    have sub : S.filter (·≤4^n) ⊆ insert 0 (U.filter (·≤4^n)) := by
      intro x hx
      by_cases z : x=0
      · simp [z]
      · obtain ⟨hs,low⟩ := mem_filter.mp hx
        exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨z,hs⟩,low⟩)
    have zero : 0∉U.filter (·≤4^n) := by simp [U]
    have bound := sum_le_sum_of_subset_of_nonneg sub
      (f:=weight (4^n)) (by intros; positivity)
    rw [sum_insert zero] at bound
    have w0 := shell_weight (j:=0) (k:=n) (a:=0) (by omega) (by simp)
    simp only [Nat.sub_zero] at w0
    omega
  have b : (∑ x ∈ S.filter (·≤4^n), weight (4^n) x) ≤
      3*2^n+2*band U 0 n := by
    nlinarith only [rangeSum,early,Nat.mul_le_mul_left (2^n) c1]
  have square (a b : ℕ) : (a+b)^2≤2*a^2+2*b^2 := by
    zify
    nlinarith only [sq_nonneg ((a:ℤ)-b)]
  have sq := (Nat.pow_le_pow_left b 2).trans (square _ _)
  rw [mul_pow,mul_pow,two_sq] at sq
  have energy := prefix_band_square us pos n
  nlinarith only [sq,energy,Nat.zero_le ((4:ℕ)^n)]

/-- A dyadic outer population controls the single endpoint statistic at
that horizon. This includes imperfect rulers and rulers containing zero. -/
theorem weighted_square {A : Set ℕ} (sid : IsSidon A) (n : ℕ) :
    (weighted A (4^n))^2≤1042*(n+1)*4^n*((marks A (4^n+4^n)).card)^2 := by
  let S := marks A (4^n)
  have sub : (S:Set ℕ)⊆A := fun _ hx => (mem_marks.mp hx).1
  have e : S.filter (·≤4^n)=S := by
    ext x
    simp only [mem_filter,and_iff_left_iff_imp]
    exact fun h => (mem_marks.mp h).2
  have hs : IsSidon (S:Set ℕ) := fun a ha b hb c hc d hd =>
    sid a (sub ha) b (sub hb) c (sub hc) d (sub hd)
  have cost := mark_weight_square hs n
  rw [e] at cost
  have upper := (weighted_sandwich (A:=A) (X:=4^n) (N:=4^n) le_rfl).2
  have sq := Nat.pow_le_pow_left upper 2
  rw [mul_pow] at sq
  exact sq.trans (by simpa [S,mul_comm] using
    Nat.mul_le_mul_left ((marks A (4^n+4^n)).card^2) cost)

end W96PeakEndpointUpper

namespace W96EndpointCode

open Finset W96PeakEndpointCounts
open scoped Classical

noncomputable section

/-- Every positive difference has either its unique lower mark, shifted by one,
or a zero entry. The value at zero is immaterial to the sum. -/
theorem exists_code {A : Set ℕ} (sid : IsSidon A) :
    ∃ b : ℕ → ℕ, ∀ i, 0 < i → ∀ x, b i = x + 1 ↔ x ∈ A ∧ x + i ∈ A := by
  classical
  let P (i x : ℕ) := x ∈ A ∧ x + i ∈ A
  let b (i : ℕ) := if h : ∃ x, P i x then h.choose + 1 else 0
  refine ⟨b, ?_⟩
  intro i hi x
  by_cases h : ∃ z, P i z
  · have hp := h.choose_spec
    change h.choose ∈ A ∧ h.choose + i ∈ A at hp
    simp only [b, dif_pos h]
    constructor
    · intro eq
      have ex : h.choose = x := by omega
      simpa only [← ex] using hp
    · rintro ⟨hx, hxi⟩
      rcases sid (h.choose+i) hp.2 (x+i) hxi x hx h.choose hp.1 (by omega) with e | e
      · have ex := e.2
        omega
      · have impossible := e.1
        omega
  · constructor
    · intro eq
      simp [b, h] at eq
    · intro hx
      exact (h ⟨x, hx⟩).elim

/-- The one-sum code records exactly the oriented-pair statistic, including
gaps that never occur and gaps whose only lower mark exceeds the horizon. -/
theorem weighted_code {A : Set ℕ} {b : ℕ → ℕ}
    (rep : ∀ i, 0 < i → ∀ x, b i = x + 1 ↔ x ∈ A ∧ x + i ∈ A) (N : ℕ) :
    weighted A N = ∑ i ∈ Icc 1 N, Nat.sqrt (N / b i) := by
  have lab (p : ℕ × ℕ) (hp : p ∈ pairs A N N) : b (p.2-p.1) = p.1+1 := by
    rcases p with ⟨x,y⟩
    obtain ⟨hx, _, hy, lt, _⟩ := mem_pairs.mp hp
    exact (rep (y-x) (by omega) x).mpr ⟨hx, by rwa [show x + (y-x) = y by omega]⟩
  have inj : Set.InjOn (fun p : ℕ × ℕ => p.2-p.1) (pairs A N N : Set (ℕ × ℕ)) := by
    rintro ⟨x,y⟩ hp ⟨u,v⟩ hq same
    obtain ⟨_, _, _, xy, _⟩ := mem_pairs.mp hp
    obtain ⟨_, _, _, uv, _⟩ := mem_pairs.mp hq
    change y-x = v-u at same
    have ex := lab (x,y) hp
    have eu := lab (u,v) hq
    change b (y-x) = x+1 at ex
    change b (v-u) = u+1 at eu
    rw [same] at ex
    exact Prod.ext (by omega) (by omega)
  have inc : observed A N N ⊆ Icc 1 N := fun _ hd =>
    mem_Icc.mpr ⟨(mem_observed.mp hd).1, (mem_observed.mp hd).2.1⟩
  calc
    weighted A N = ∑ p ∈ pairs A N N, Nat.sqrt (N / b (p.2-p.1)) := by
      exact sum_congr rfl (fun p hp => by rw [lab p hp]; rfl)
    _ = ∑ i ∈ observed A N N, Nat.sqrt (N / b i) := by
      unfold observed
      rw [sum_image inj]
    _ = ∑ i ∈ Icc 1 N, Nat.sqrt (N / b i) := by
      apply sum_subset inc
      intro i hi hmissing
      obtain ⟨ip, le⟩ := mem_Icc.mp hi
      rcases Nat.eq_zero_or_pos (b i) with z | positive
      · simp [z]
      · have ht := (rep i ip (b i-1)).mp (by omega)
        have big : N < b i := by
          by_contra! low
          exact hmissing (mem_observed.mpr ⟨ip, le, b i-1, ht.1, by omega, ht.2⟩)
        simp [Nat.div_eq_of_lt big]

private theorem cardinal_id {A : Set ℕ} (positive : ∀ a ∈ A, 1 ≤ a) (N : ℕ) :
    (marks A N).card = (A ∩ Set.Icc 1 N).ncard := by
  have eq : (marks A N : Set ℕ) = A ∩ Set.Icc 1 N := by
    ext a
    simp only [mem_coe, mem_marks, Set.mem_inter_iff, Set.mem_Icc]
    exact ⟨fun h => ⟨h.1, positive a h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [← eq, Set.ncard_coe_finset]

/-- A bounded critical dyadic counting profile supplies a linear upper bound at
every integer horizon. The constant depends only on the eventual dyadic cap. -/
theorem regular_upper {A : Set ℕ} (sid : IsSidon A) {C J : ℕ}
    (up : ∀ j ≥ J, (marks A (2 ^ j)).card ^ 2 * j ≤ C * 2 ^ j) :
    ∀ N ≥ 4 ^ J, weighted A N ≤ 4 * (2084*C+1) * N := by
  intro N hN
  have pos : 0 < N := (by positivity : 0 < (4:ℕ)^J).trans_le hN
  let n := Nat.log 4 N + 1
  let X : ℕ := 4 ^ n
  have lo : N ≤ X := (Nat.lt_pow_succ_log_self (by decide : 1 < 4) N).le
  have hi : X ≤ 4*N := by
    have h := Nat.pow_log_le_self 4 pos.ne'
    dsimp [X, n]
    rw [pow_succ]
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_right 4 h
  have start : J ≤ Nat.log 4 N := Nat.le_log_of_pow_le (by decide) hN
  have jJ : J ≤ 2*n+1 := by dsimp [n]; omega
  have eq : 2 ^ (2*n+1) = X+X := by
    rw [pow_succ, pow_mul]
    change (4:ℕ)^n*2 = 4^n+4^n
    omega
  have hprefix := up (2*n+1) jJ
  rw [eq] at hprefix
  let c := (marks A (X+X)).card
  have small : c^2*(n+1) ≤ C*(X+X) :=
    (Nat.mul_le_mul_left (c^2) (show n+1≤2*n+1 by omega)).trans hprefix
  have square := W96PeakEndpointUpper.weighted_square sid n
  change (weighted A X)^2 ≤ 1042*(n+1)*X*c^2 at square
  have sq : (weighted A X)^2 ≤ 2084*C*X^2 := by
    nlinarith only [square, Nat.mul_le_mul_left (1042*X) small]
  let D := 2084*C+1
  have large : 2084*C ≤ D^2 := by
    dsimp [D]
    nlinarith only [Nat.zero_le (C^2), Nat.zero_le C]
  have cap : weighted A X ≤ D*X := by
    by_contra! fail
    have extra := Nat.pow_le_pow_left (show D*X+1 ≤ weighted A X by omega) 2
    nlinarith only [sq, extra, Nat.mul_le_mul_right (X^2) large, Nat.zero_le (D*X)]
  exact ((weighted_mono A lo).trans cap).trans (by
    simpa only [D, Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left D hi)

/-- Both endpoints of the bounded regular profile transfer to the one-sum
integer observable. No assumption that all differences are represented. -/
theorem regular_transport (A : Set ℕ) (positive : ∀ a ∈ A, 1 ≤ a) (sid : IsSidon A)
    (d C J : ℕ)
    (lower : ∀ j ≥ J, 2 ^ j < d * (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j)
    (upper : ∀ j ≥ J, (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ C * 2 ^ j) :
    ∃ (b : ℕ → ℕ) (m M U : ℕ),
      (∀ i, 0 < i → ∀ x, b i = x + 1 ↔ x ∈ A ∧ x + i ∈ A) ∧
      ∀ N ≥ U,
        let S := ∑ i ∈ Finset.Icc 1 N, Nat.sqrt (N / b i)
        N ≤ m * S ∧ S ≤ M * N := by
  obtain ⟨b, rep⟩ := exists_code sid
  obtain ⟨U, low⟩ := weighted_eventual_lower (A:=A) (d:=d) (J:=J) (by
    intro j hj
    rw [cardinal_id positive]
    calc
      2 ^ j ≤ d * (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j := (lower j hj).le
      _ = _ := by ac_rfl)
  have hi := regular_upper sid (C:=C) (J:=J) (by
    intro j hj
    rw [cardinal_id positive]
    exact upper j hj)
  refine ⟨b, 33554432*d, 4*(2084*C+1), max U (4^J), rep, ?_⟩
  intro N hN
  change N ≤ 33554432*d*(∑ i ∈ Icc 1 N, Nat.sqrt (N / b i)) ∧
    (∑ i ∈ Icc 1 N, Nat.sqrt (N / b i)) ≤ 4*(2084*C+1)*N
  rw [← weighted_code rep N]
  exact ⟨low N ((le_max_left _ _).trans hN), hi N ((le_max_right _ _).trans hN)⟩

end

end W96EndpointCode

end W96RegularEndpoint

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1.H1 :=
  W96RegularEndpoint.W96EndpointCode.regular_transport
