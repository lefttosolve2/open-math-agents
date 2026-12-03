import OMAReductions.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1_H2_R1
import Mathlib
import Mathlib.Combinatorics.SetFamily.HarrisKleitman
import Mathlib.Probability.CentralLimitTheorem

/-! A positive square-root first moment and exponential control of both overlap tails. Seidel switching lemmas credited to @bioneye. -/

section
/- A finite entropy lower bound for products of external degree tails, together with a
strict numerical certificate for the proposed small-margin first-moment estimate. -/
namespace Green91FirstMomentTilt
open Finset
open scoped BigOperators

theorem finite_tilt {X : Type} [Fintype X] [Nonempty X] (p q f : X → ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (hf : ∀ x, 0 < f x) (hqsum : ∑ x, q x = 1) :
    (∑ x, q x * Real.log (f x)) - (∑ x, q x * Real.log (q x / p x)) ≤
      Real.log (∑ x, p x * f x) := by
  let Z := ∑ x, p x * f x
  have hz : 0 < Z := Finset.sum_pos (fun x _ => mul_pos (hp x) (hf x)) univ_nonempty
  have point (x : X) : q x * Real.log (f x) - q x * Real.log (q x / p x) ≤
      q x * Real.log Z + (p x * f x / Z - q x) := by
    have r := Real.log_le_sub_one_of_pos (div_pos (mul_pos (hp x) (hf x)) (mul_pos (hq x) hz))
    rw [Real.log_div (mul_pos (hp x) (hf x)).ne' (mul_pos (hq x) hz).ne',
      Real.log_mul (hp x).ne' (hf x).ne',Real.log_mul (hq x).ne' hz.ne'] at r
    have hr := mul_le_mul_of_nonneg_left r (hq x).le
    have cancel : q x * (p x * f x / (q x * Z)) = p x * f x / Z := by
      field_simp [(hq x).ne',hz.ne']
    simp only [mul_sub,cancel,mul_one] at hr
    rw [Real.log_div (hq x).ne' (hp x).ne']
    nlinarith only [hr]
  have bound := Finset.sum_le_sum (s:=univ) (fun x _ => point x)
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_div,hqsum,
    show (∑ i, p i * f i) = Z from rfl,div_self hz.ne'] at bound
  simpa only [one_mul,sub_self,add_zero] using bound

/-- This finite bound applies when, conditionally on an internal configuration, the
external tests are independent and have positive success probabilities. -/
theorem finite_product_tilt {X I : Type} [Fintype X] [Nonempty X] [Fintype I] (p q : X → ℝ)
    (tail : X → I → ℝ) (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (ht : ∀ x i, 0 < tail x i) (hqsum : ∑ x, q x = 1) :
    (∑ i, ∑ x, q x * Real.log (tail x i)) - (∑ x, q x * Real.log (q x / p x)) ≤
      Real.log (∑ x, p x * ∏ i, tail x i) := by
  have bound := finite_tilt p q (fun x => ∏ i, tail x i) hp hq
    (fun x => prod_pos (fun i _ => ht x i)) hqsum
  simp_rw [Real.log_prod (fun i _ => (ht _ i).ne'),mul_sum] at bound
  simpa only [Finset.sum_comm (s:=univ) (t:=univ) (f:=fun (x : X) (i : I) => q x * Real.log (tail x i))] using bound

theorem entropy_gain : let α : ℝ := 1/16
    let l : ℝ := 3/4
    let c : ℝ := 1/2000
    let M := (2*α*l - 2*c) / Real.sqrt (1-α)
    (19/10000 : ℝ) < Real.sqrt (2/Real.pi)*M - (M^2+α/(1-α))/2-α*l^2 := by
  dsimp only
  have piBound := Real.pi_lt_d2
  have piPositive := Real.pi_pos
  have a : (79/100 : ℝ) < Real.sqrt (2/Real.pi) := by
    rw [← Real.sqrt_sq (show 0 ≤ (79/100 : ℝ) by norm_num),Real.sqrt_lt_sqrt_iff (by positivity)]
    rw [lt_div_iff₀ piPositive]
    nlinarith
  let M := (2*(1/16 : ℝ)*(3/4)-2*(1/2000)) / Real.sqrt (1-1/16 : ℝ)
  have rootpos : 0 < Real.sqrt (1-1/16 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have rootlo : (967/1000 : ℝ) < Real.sqrt (1-1/16 : ℝ) := by
    apply Real.lt_sqrt_of_sq_lt; norm_num
  have roothi : Real.sqrt (1-1/16 : ℝ) < (97/100 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have lo : (95/1000 : ℝ) < M := by
    dsimp only [M]
    rw [lt_div_iff₀ rootpos]
    nlinarith
  have hi : M < (96/1000 : ℝ) := by
    rw [show M = _ from rfl,div_lt_iff₀ rootpos]
    nlinarith
  change (19/10000 : ℝ) < Real.sqrt (2/Real.pi)*M - (M^2+(1/16)/(1-1/16))/2 - (1/16)*(3/4)^2
  have product := mul_lt_mul_of_pos_right a (show 0 < M by linarith)
  have sq := mul_self_lt_mul_self (show 0 ≤ M by linarith) hi
  nlinarith

end Green91FirstMomentTilt
end

section
/- Exact normalization, one-coordinate marginals and relative entropy for the
Bernoulli product law on a finite collection of potential graph edges. -/
namespace Green91EdgeTilt
open Finset
open scoped Classical

def bit (q : ℝ) (b : Bool) : ℝ := if b then q else 1-q
noncomputable def mass {E : Type} [Fintype E] (q : ℝ) (x : E → Bool) : ℝ := ∏ e, bit q (x e)
noncomputable def binaryKL (q p : ℝ) := q * Real.log (q/p) + (1-q)*Real.log ((1-q)/(1-p))

theorem bit_pos {q : ℝ} (h : 0 < q) (h' : q < 1) (b : Bool) : 0 < bit q b := by
  cases b <;> simp [bit,h,h']
theorem mass_pos {E : Type} [Fintype E] {q : ℝ} (h : 0 < q) (h' : q < 1) (x : E → Bool) :
    0 < mass q x := prod_pos fun e _ => bit_pos h h' (x e)

theorem mass_sum (E : Type) [Fintype E] (q : ℝ) : (∑ x : E → Bool, mass q x) = 1 := by
  unfold mass
  rw [← Fintype.prod_sum]
  simp [bit]

theorem marginal {E : Type} [Fintype E] (q : ℝ) (i : E) (g : Bool → ℝ) :
    (∑ x : E → Bool, mass q x * g (x i)) = q * g true + (1-q)*g false := by
  classical
  let w (e : E) (b : Bool) := bit q b * (if e=i then g b else 1)
  have expand (x : E → Bool) : mass q x * g (x i) = ∏ e, w e (x e) := by
    dsimp only [w,mass]
    rw [prod_mul_distrib]
    simp
  simp_rw [expand]
  rw [← Fintype.prod_sum]
  have sums (e : E) : (∑ b : Bool, w e b) = if e=i then q*g true + (1-q)*g false else 1 := by
    by_cases h : e=i <;> simp [w,bit,h]
  simp_rw [sums]
  simp

theorem product_KL (E : Type) [Fintype E] {p q : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hq : 0 < q) (hq' : q < 1) :
    (∑ x : E → Bool, mass q x * Real.log (mass q x / mass p x)) = Fintype.card E * binaryKL q p := by
  let g (b : Bool) := Real.log (bit q b) - Real.log (bit p b)
  have expand (x : E → Bool) : Real.log (mass q x / mass p x) = ∑ i, g (x i) := by
    rw [Real.log_div (mass_pos hq hq' x).ne' (mass_pos hp hp' x).ne']
    simp only [mass,Real.log_prod (fun i _ => (bit_pos hq hq' (x i)).ne'),
      Real.log_prod (fun i _ => (bit_pos hp hp' (x i)).ne'),g,sum_sub_distrib]
  simp_rw [expand,mul_sum]
  rw [sum_comm]
  simp_rw [marginal]
  have ident : q * g true + (1-q)*g false = binaryKL q p := by
    simp [g,bit,binaryKL,Real.log_div hq.ne' hp.ne',
      Real.log_div (sub_pos.mpr hq').ne' (sub_pos.mpr hp').ne']
  simp [ident]

theorem half_mass {E : Type} [Fintype E] (x : E → Bool) :
    mass (1/2) x = 1/(2 : ℝ)^Fintype.card E := by
  have const (b : Bool) : bit (1/2) b = 1/2 := by cases b <;> norm_num [bit]
  simp only [mass,const,prod_const,card_univ,div_pow,one_pow]

theorem uniform_tilt {E I : Type} [Fintype E] [Fintype I] {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (tail : (E → Bool) → I → ℝ) (ht : ∀ x i, 0 < tail x i) :
    (∑ i, ∑ x, mass q x * Real.log (tail x i)) - Fintype.card E * binaryKL q (1/2) ≤
      Real.log ((∑ x : E → Bool, ∏ i, tail x i) / 2^Fintype.card E) := by
  have result := Green91FirstMomentTilt.finite_product_tilt
    (mass (1/2) : (E → Bool) → ℝ) (mass q) tail (mass_pos (by norm_num) (by norm_num))
    (mass_pos hq hq') ht (mass_sum E q)
  rw [product_KL E (by norm_num) (by norm_num) hq hq'] at result
  simp_rw [half_mass] at result
  rw [← mul_sum] at result
  simpa only [one_div,div_eq_inv_mul,mul_one] using result

end Green91EdgeTilt
end

section
/- The exact binomial law of the number of active Bernoulli coordinates in
any fixed subset, with an arbitrary real test function. -/
namespace Green91BinomialDegree
open Finset Green91EdgeTilt
open scoped Classical

variable {E : Type} [Fintype E]

theorem cylinder (q : ℝ) (s : Finset E) (y : E → Bool) :
    (∑ x : E → Bool, if ∀ i ∈ s, x i = y i then mass q x else 0) = ∏ i ∈ s, bit q (y i) := by
  classical
  let w (e : E) (b : Bool) := if e ∈ s ∧ b ≠ y e then 0 else bit q b
  have one (x : E → Bool) : (if ∀ i ∈ s, x i = y i then mass q x else 0) = ∏ i, w i (x i) := by
    by_cases h : ∀ i ∈ s, x i = y i
    · rw [if_pos h]
      apply prod_congr rfl
      intro i _
      exact (if_neg (by rintro ⟨hi,ne⟩; exact ne (h i hi))).symm
    · rw [if_neg h]
      push Not at h
      obtain ⟨i,hi,ne⟩ := h
      exact (prod_eq_zero (mem_univ i) (show w i (x i) = 0 by simp [w,hi,ne])).symm
  have sums (i : E) : (∑ b : Bool, w i b) = if i ∈ s then bit q (y i) else 1 := by
    cases he : y i <;> by_cases hi : i ∈ s <;> simp [w,bit,he,hi]
  simp_rw [one]
  rw [← Fintype.prod_sum]
  simp_rw [sums]
  simp

noncomputable def active (s : Finset E) (x : E → Bool) := s.filter fun i => x i = true

theorem pattern (q : ℝ) (s t : Finset E) (ht : t ⊆ s) :
    (∑ x : E → Bool, if active s x = t then mass q x else 0) = q^t.card*(1-q)^(s.card-t.card) := by
  classical
  let y (i : E) := decide (i ∈ t)
  have cond (x : E → Bool) : active s x = t ↔ ∀ i ∈ s, x i = y i := by
    constructor
    · intro he i hi
      have mem : x i = true ↔ i ∈ t := by simpa only [active,mem_filter,hi,true_and] using Finset.ext_iff.mp he i
      cases hx : x i <;> simp [y,← mem,hx]
    · intro h
      ext i
      by_cases hi : i ∈ s
      · simp [active,hi,h i hi,y]
      · simp [active,hi,show i ∉ t from fun a => hi (ht a)]
  simp_rw [cond]
  rw [cylinder,← prod_sdiff ht]
  have yes : (∏ i ∈ t, bit q (y i)) = q^t.card := by
    calc _ = ∏ _i ∈ t, q := prod_congr rfl fun i hi => by simp [bit,y,hi]
         _ = _ := by simp
  have no : (∏ i ∈ s \ t, bit q (y i)) = (1-q)^(s.card-t.card) := by
    calc _ = ∏ _i ∈ s \ t, (1-q) := prod_congr rfl fun i hi => by simp [bit,y,(mem_sdiff.mp hi).2]
         _ = _ := by simp [card_sdiff_of_subset ht]
  rw [no,yes,mul_comm]

noncomputable def binMean (r : ℕ) (q : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (r+1), (r.choose k : ℝ) * (q^k * (1-q)^(r-k) * g k)

theorem subset_binomial (q : ℝ) (s : Finset E) (g : ℕ → ℝ) :
    (∑ x : E → Bool, mass q x * g (active s x).card) = binMean s.card q g := by
  classical
  let f (k : ℕ) := q^k * (1-q)^(s.card-k) * g k
  have expand (x : E → Bool) : mass q x * g (active s x).card =
      ∑ t ∈ s.powerset, (if active s x = t then mass q x else 0)*g t.card := by
    have mem : active s x ∈ s.powerset := mem_powerset.mpr (filter_subset _ _)
    simp [ite_mul,mem]
  simp_rw [expand]
  rw [sum_comm]
  calc
    _ = ∑ t ∈ s.powerset, f t.card := by
      apply sum_congr rfl
      intro t ht
      rw [← sum_mul,pattern q s t (mem_powerset.mp ht)]
    _ = _ := by
      have maps (t : Finset E) (ht : t ∈ s.powerset) : t.card ∈ range (s.card+1) :=
        mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp ht)))
      rw [← sum_fiberwise_of_maps_to' maps f]
      apply sum_congr rfl
      intro k _
      have eq : (s.powerset.filter fun t => t.card=k) = s.powersetCard k := by ext; simp
      simp only [eq,sum_const,nsmul_eq_mul,card_powersetCard,f]

end Green91BinomialDegree
end

section
/- Splitting a uniformly enumerated graph into two induced graphs and the
Boolean matrix of edges between their vertex sets. -/
namespace Green91BlockCount
open Finset
open scoped Classical
variable {A B : Type} [Fintype A] [Fintype B]

def glue (E : A → B → Bool) (G : SimpleGraph A) (H : SimpleGraph B) : SimpleGraph (A ⊕ B) where
  Adj
    | .inl a, .inl b => G.Adj a b
    | .inr a, .inr b => H.Adj a b
    | .inl a, .inr b => E a b
    | .inr b, .inl a => E a b
  symm := ⟨by rintro (a|a) (b|b) h
              · exact h.symm
              · exact h
              · exact h
              · exact h.symm⟩
  loopless := ⟨by rintro (a|b)
                  · exact G.loopless.irrefl a
                  · exact H.loopless.irrefl b⟩

noncomputable def splitEdges : SimpleGraph (A ⊕ B) ≃ (A → B → Bool) × SimpleGraph A × SimpleGraph B where
  toFun G := (fun a b => decide (G.Adj (.inl a) (.inr b)),G.comap Sum.inl,G.comap Sum.inr)
  invFun x := glue x.1 x.2.1 x.2.2
  left_inv G := by
    ext x y
    cases x <;> cases y <;> simp [glue,SimpleGraph.adj_comm]
  right_inv := by
    rintro ⟨E,G,H⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext a b
      cases h : E a b <;> simp [glue,h]
    · ext a b; rfl
    · ext a b; rfl

noncomputable def row (E : A → B → Bool) (a : A) := (univ.filter fun b => E a b = true).card
noncomputable def col (E : A → B → Bool) (b : B) := (univ.filter fun a => E a b = true).card

private theorem degree_sum {X : Type} [Fintype X] (K : SimpleGraph X) (v : X) :
    K.degree v = ∑ w : X, if K.Adj v w then 1 else 0 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.neighborFinset_eq_filter,card_filter]

theorem degree_left (E : A → B → Bool) (G : SimpleGraph A) (H : SimpleGraph B) (a : A) :
    (glue E G H).degree (.inl a) = G.degree a + row E a := by
  classical
  rw [degree_sum,degree_sum,row,card_filter,Fintype.sum_sum_type]
  congr 1
  apply sum_congr rfl
  intro i _
  cases h : E a i <;> simp [glue,h]

theorem degree_right (E : A → B → Bool) (G : SimpleGraph A) (H : SimpleGraph B) (b : B) :
    (glue E G H).degree (.inr b) = H.degree b + col E b := by
  classical
  rw [degree_sum,degree_sum,col,card_filter,Fintype.sum_sum_type,add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  cases h : E i b <;> simp [glue,h]

def invert (E : A → B → Bool) : A → B → Bool := fun a b => !(E a b)

omit [Fintype A] in
theorem row_invert (E : A → B → Bool) (a : A) :
    row (invert E) a = Fintype.card B - row E a := by
  classical
  have eq : (univ.filter fun b => invert E a b = true) = (univ.filter fun b => E a b = true)ᶜ := by
    ext b; cases h : E a b <;> simp [invert,h]
  rw [row,eq,card_compl,row]

omit [Fintype B] in
theorem col_invert (E : A → B → Bool) (b : B) :
    col (invert E) b = Fintype.card A - col E b := by
  classical
  have eq : (univ.filter fun a => invert E a b = true) = (univ.filter fun a => E a b = true)ᶜ := by
    ext a; cases h : E a b <;> simp [invert,h]
  rw [col,eq,card_compl,col]

def threshold (d : ℝ) (q e : ℕ) := d - min (e : ℝ) (q-e : ℕ)

theorem min_degrees_iff (d : ℝ) (E : A → B → Bool) (G : SimpleGraph A) (H : SimpleGraph B) :
    ((∀ v, d ≤ ((glue E G H).degree v : ℝ)) ∧ ∀ v, d ≤ ((glue (invert E) G H).degree v : ℝ)) ↔
    (∀ a, threshold d (Fintype.card B) (row E a) ≤ (G.degree a : ℝ)) ∧
    ∀ b, threshold d (Fintype.card A) (col E b) ≤ (H.degree b : ℝ) := by
  have one (q e z : ℕ) : (d ≤ ((z+e : ℕ) : ℝ) ∧ d ≤ ((z+(q-e) : ℕ) : ℝ)) ↔ threshold d q e ≤ (z : ℝ) := by
    simp only [Nat.cast_add,threshold,sub_le_iff_le_add,add_min,le_min_iff]
  simp only [Sum.forall,degree_left,degree_right,row_invert,col_invert]
  constructor
  · intro ⟨⟨a,b⟩,a',b'⟩
    exact ⟨fun x => (one ..).mp ⟨a x,a' x⟩,fun y => (one ..).mp ⟨b y,b' y⟩⟩
  · intro ⟨a,b⟩
    exact ⟨⟨fun x => ((one ..).mpr (a x)).1,fun y => ((one ..).mpr (b y)).1⟩,
      fun x => ((one ..).mpr (a x)).2,fun y => ((one ..).mpr (b y)).2⟩

noncomputable def degreeCount {U : Type} [Fintype U] (d : U → ℝ) : ℕ :=
  (univ.filter fun G : SimpleGraph U => ∀ u, d u ≤ (G.degree u : ℝ)).card

theorem count_split (d : ℝ) :
    (univ.filter fun K : SimpleGraph (A ⊕ B) =>
      let (E,G,H) := splitEdges K
      (∀ v, d ≤ ((glue E G H).degree v : ℝ)) ∧ ∀ v, d ≤ ((glue (invert E) G H).degree v : ℝ)).card =
    ∑ E : A → B → Bool, degreeCount (fun a => threshold d (Fintype.card B) (row E a)) *
      degreeCount (fun b => threshold d (Fintype.card A) (col E b)) := by
  classical
  let P (x : (A → B → Bool) × SimpleGraph A × SimpleGraph B) :=
    (∀ a, threshold d (Fintype.card B) (row x.1 a) ≤ (x.2.1.degree a : ℝ)) ∧
    ∀ b, threshold d (Fintype.card A) (col x.1 b) ≤ (x.2.2.degree b : ℝ)
  let T := univ.filter P
  trans T.card
  · apply Finset.card_bijective splitEdges splitEdges.bijective
    intro K
    simp only [T,mem_filter,mem_univ,true_and]
    exact min_degrees_iff d _ _ _
  · unfold T
    rw [card_filter,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro E _
    rw [Fintype.sum_prod_type]
    let L (G : SimpleGraph A) := ∀ a, threshold d (Fintype.card B) (row E a) ≤ (G.degree a : ℝ)
    let R (H : SimpleGraph B) := ∀ b, threshold d (Fintype.card A) (col E b) ≤ (H.degree b : ℝ)
    unfold degreeCount
    rw [card_filter,card_filter,sum_mul]
    apply sum_congr rfl
    intro G _
    rw [mul_sum]
    apply sum_congr rfl
    intro H _
    change (if L G ∧ R H then 1 else 0) = (if L G then 1 else 0) * (if R H then 1 else 0)
    by_cases hL : L G <;> by_cases hR : R H <;> simp [hL,hR]

end Green91BlockCount
end

section
/- Uniform graph probability formulas from the merged Green91.green_91 proof. -/
open Filter Asymptotics MeasureTheory ProbabilityTheory Finset
open scoped Topology

namespace Green91Proof

open Green91
open scoped Classical

/- ## Section 1: Bridge between `prob n` and finite counting -/

section Bridge

/-- Non-diagonal unordered pairs of vertices in `Fin n`. -/
abbrev NonDiagSym2 (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

lemma card_nonDiagSym2 (n : ℕ) : Fintype.card (NonDiagSym2 n) = n.choose 2 := by
  have h : Fintype.card (↥((Sym2.diagSet : Set (Sym2 (Fin n)))ᶜ)) = n.choose 2 := by
    have h0 := @Sym2.card_diagSet_compl (Fin n) _ _
    rwa [Fintype.card_fin] at h0
  rw [← h]
  refine Fintype.card_congr
    { toFun := fun ⟨e, he⟩ => ⟨e, he⟩
      invFun := fun ⟨e, he⟩ => ⟨e, he⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Explicit equivalence between `SimpleGraph (Fin n)` and Boolean functions on `NonDiagSym2 n`. -/
noncomputable def simpleGraphEquivEdgeFn (n : ℕ) :
    SimpleGraph (Fin n) ≃ (NonDiagSym2 n → Bool) where
  toFun G e := decide (e.1 ∈ G.edgeSet)
  invFun f := SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | ∃ h : ¬ e.IsDiag, f ⟨e, h⟩ = true}
  left_inv G := by
    ext u v
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨_, huv⟩, _⟩; exact huv
    · intro huv
      have hne : u ≠ v := G.ne_of_adj huv
      refine ⟨⟨?_, huv⟩, hne⟩
      simpa [Sym2.mk_isDiag_iff] using hne
  right_inv f := by
    funext ⟨e, he⟩
    have hnd : e ∉ (Sym2.diagSet : Set (Sym2 (Fin n))) := he
    simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq,
      hnd, not_false_eq_true, and_true]
    cases hf : f ⟨e, he⟩ <;> simp [he, hf]

lemma card_simpleGraph (n : ℕ) :
    Fintype.card (SimpleGraph (Fin n)) = 2 ^ n.choose 2 := by
  rw [Fintype.card_congr (simpleGraphEquivEdgeFn n), Fintype.card_fun, Fintype.card_bool,
    card_nonDiagSym2]

lemma prob_eq_card_mul (n : ℕ) (P : SimpleGraph (Fin n) → Prop) :
    prob n P = ((Finset.univ.filter P).card : ENNReal) * ((1 / 2 : ENNReal) ^ n.choose 2) := by
  unfold prob
  set μ := SimpleGraph.binomialRandom (Fin n) ⟨1 / 2, by norm_num⟩
  have hsingle : ∀ G : SimpleGraph (Fin n), μ {G} = (1 / 2 : ENNReal) ^ n.choose 2 := by
    intro G
    rw [SimpleGraph.binomialRandom_singleton]
    have hp : (unitInterval.toNNReal ⟨1 / 2, by norm_num⟩ : ENNReal) = 1 / 2 := by
      have hnn : unitInterval.toNNReal ⟨1 / 2, by norm_num⟩ = (2 : NNReal)⁻¹ := by
        apply NNReal.coe_injective
        change (1 / 2 : ℝ) = ((2 : NNReal)⁻¹ : ℝ)
        norm_num
      rw [hnn, ENNReal.coe_inv two_ne_zero, one_div]
      rfl
    have hsp : (unitInterval.toNNReal (unitInterval.symm ⟨1 / 2, by norm_num⟩) : ENNReal) = 1 / 2 := by
      have hnn : unitInterval.toNNReal (unitInterval.symm ⟨1 / 2, by norm_num⟩) = (2 : NNReal)⁻¹ := by
        apply NNReal.coe_injective
        change (1 - 1 / 2 : ℝ) = ((2 : NNReal)⁻¹ : ℝ)
        norm_num
      rw [hnn, ENNReal.coe_inv two_ne_zero, one_div]
      rfl
    rw [hp, hsp, ← pow_add, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hle : G.edgeSet.ncard ≤ n.choose 2 := by
      have hsub : G.edgeSet ⊆ (Sym2.diagSet : Set (Sym2 (Fin n)))ᶜ :=
        SimpleGraph.edgeSet_subset_compl_diagSet G
      calc G.edgeSet.ncard ≤ ((Sym2.diagSet : Set (Sym2 (Fin n)))ᶜ).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = Nat.card (↥((Sym2.diagSet : Set (Sym2 (Fin n)))ᶜ)) := Nat.card_coe_set_eq _
        _ = Fintype.card (↥((Sym2.diagSet : Set (Sym2 (Fin n)))ᶜ)) := (Fintype.card_eq_nat_card).symm
        _ = n.choose 2 := by
            have h0 := @Sym2.card_diagSet_compl (Fin n) _ _
            rwa [Fintype.card_fin] at h0
    rw [Nat.add_sub_of_le hle]
  have hset : {G : SimpleGraph (Fin n) | P G} =
      ⋃ G ∈ (Finset.univ.filter P : Finset (SimpleGraph (Fin n))),
        ({G} : Set (SimpleGraph (Fin n))) := by
    ext G
    simp
  rw [hset, measure_biUnion_finset]
  · simp [hsingle]
  · intro G₁ _ G₂ _ hne
    exact Set.disjoint_singleton.2 hne
  · intro G _
    have h1 : ({G} : Set (SimpleGraph (Fin n))) =
        SimpleGraph.edgeSet ⁻¹' ({G.edgeSet} : Set (Set (Sym2 (Fin n)))) := by
      ext H
      simp
    rw [h1]
    apply SimpleGraph.measurable_edgeSet
    have h2 : ({G.edgeSet} : Set (Set (Sym2 (Fin n)))) =
        ⋂ e : Sym2 (Fin n), {s : Set (Sym2 (Fin n)) | (e ∈ s) ↔ (e ∈ G.edgeSet)} := by
      ext s
      simp [Set.ext_iff]
    rw [h2]
    refine MeasurableSet.iInter fun e => ?_
    by_cases he : e ∈ G.edgeSet
    · have h3 : {s : Set (Sym2 (Fin n)) | (e ∈ s) ↔ (e ∈ G.edgeSet)} =
          {s : Set (Sym2 (Fin n)) | e ∈ s} := by ext s; simp [he]
      rw [h3]
      exact measurableSet_mem e
    · have h3 : {s : Set (Sym2 (Fin n)) | (e ∈ s) ↔ (e ∈ G.edgeSet)} =
          {s : Set (Sym2 (Fin n)) | e ∈ s}ᶜ := by ext s; simp [he]
      rw [h3]
      exact (measurableSet_mem e).compl

lemma prob_eq_ofReal_card_div (n : ℕ) (P : SimpleGraph (Fin n) → Prop) :
    prob n P = ENNReal.ofReal
      (((Finset.univ.filter P).card : ℝ) / (2 ^ n.choose 2 : ℝ)) := by
  rw [prob_eq_card_mul]
  symm
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  congr 1
  rw [← inv_pow, ENNReal.ofReal_pow (by positivity), one_div,
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp
end Bridge
end Green91Proof
end

section
/- Positive correlation for any finite family of increasing uniform graph events, and
its specialization to a cover by minimum-degree tests. -/
namespace Green91BlockHarris
open Finset Green91Proof
open scoped Classical

noncomputable def boolSets (X : Type) [Fintype X] : Finset X ≃ (X → Bool) where
  toFun S x := decide (x ∈ S)
  invFun f := univ.filter (fun x => f x = true)
  left_inv S := by ext x; simp
  right_inv f := by funext x; cases h : f x <;> simp [h]

noncomputable def graphs (n : ℕ) : Finset (NonDiagSym2 n) ≃ SimpleGraph (Fin n) :=
  (boolSets _).trans (simpleGraphEquivEdgeFn n).symm

theorem graphs_mono (n : ℕ) : Monotone (graphs n) := by
  intro S T h v w hv
  change (SimpleGraph.fromEdgeSet _).Adj _ _ at hv ⊢
  simp only [SimpleGraph.fromEdgeSet_adj,Set.mem_ofPred_eq] at hv ⊢
  obtain ⟨⟨d,hd⟩,ne⟩ := hv
  refine ⟨⟨d,?_⟩,ne⟩
  have mem : (⟨s(v,w),d⟩ : NonDiagSym2 n) ∈ S := by simpa [graphs,boolSets] using hd
  simpa [graphs,boolSets] using h mem

noncomputable def number {n : ℕ} (P : SimpleGraph (Fin n) → Prop) : ℕ := (univ.filter P).card
noncomputable def density {n : ℕ} (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  (number P : ℝ) / 2^n.choose 2

theorem count_harris {n : ℕ} (P Q : SimpleGraph (Fin n) → Prop) (hP : Monotone P) (hQ : Monotone Q) :
    number P * number Q ≤ 2^n.choose 2 * number (fun G => P G ∧ Q G) := by
  classical
  let F (R : SimpleGraph (Fin n) → Prop) := univ.filter (fun s => R (graphs n s))
  have lift (R : SimpleGraph (Fin n) → Prop) (hr : Monotone R) : IsUpperSet (↑(F R) : Set (Finset (NonDiagSym2 n))) := by
    intro a b hab ha
    exact mem_filter.mpr ⟨mem_univ _,hr (graphs_mono n hab) (mem_filter.mp ha).2⟩
  have count (R : SimpleGraph (Fin n) → Prop) : (F R).card = number R := by
    apply Finset.card_bijective (graphs n) (graphs n).bijective
    intro x
    simp [F]
  have intersection : F P ∩ F Q = F (fun G => P G ∧ Q G) := by ext; simp [F]
  have h := (lift P hP).le_card_inter_finset (lift Q hQ)
  calc
    _ = (F P).card * (F Q).card := by rw [count P,count Q]
    _ ≤ 2 ^ Fintype.card (NonDiagSym2 n) * (F P ∩ F Q).card := h
    _ = _ := by rw [intersection,count (fun G => P G ∧ Q G),card_nonDiagSym2]

theorem density_harris {n : ℕ} (P Q : SimpleGraph (Fin n) → Prop) (hP : Monotone P) (hQ : Monotone Q) :
    density P * density Q ≤ density (fun G => P G ∧ Q G) := by
  have h := count_harris P Q hP hQ
  have realH : (number P : ℝ) * number Q ≤ (2:ℝ)^n.choose 2 * number (fun G => P G ∧ Q G) := by exact_mod_cast h
  have pos : 0 < (2:ℝ)^n.choose 2 := by positivity
  unfold density
  rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos pos pos) pos]
  nlinarith only [mul_le_mul_of_nonneg_right realH pos.le]

theorem density_family {n : ℕ} {I : Type} (s : Finset I) (P : I → SimpleGraph (Fin n) → Prop)
    (hP : ∀ i, Monotone (P i)) : (∏ i ∈ s, density (P i)) ≤ density (fun G => ∀ i ∈ s, P i G) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [density,number,Green91Proof.card_simpleGraph]
  | @insert i t hi ih =>
    rw [prod_insert hi]
    have mono : Monotone (fun G => ∀ j ∈ t, P j G) := fun _ _ h hg j hj => hP j h (hg j hj)
    have nonneg : 0 ≤ density (P i) := by unfold density; positivity
    refine (mul_le_mul_of_nonneg_left ih nonneg).trans ?_
    have h := density_harris (P i) _ (hP i) mono
    simpa only [forall_mem_insert] using h

def blockTest {n : ℕ} (d : ℝ) (s : Finset (Fin n)) (G : SimpleGraph (Fin n)) :=
  ∀ v ∈ s, d ≤ (G.degree v : ℝ)

theorem cover_lower {n : ℕ} {I : Type} (t : Finset I) (S : I → Finset (Fin n)) (d : ℝ)
    (covers : ∀ v, ∃ i ∈ t, v ∈ S i) :
    (∏ i ∈ t, density (blockTest d (S i))) ≤ density (n:=n) (fun G => ∀ v, d ≤ (G.degree v : ℝ)) := by
  have good (i : I) : Monotone (blockTest d (S i)) := by
    intro G H h good v hv
    exact (good v hv).trans (Nat.cast_le.mpr (SimpleGraph.degree_le_of_le (v:=v) h))
  have eq : (fun G => ∀ i ∈ t, blockTest d (S i) G) = (fun G : SimpleGraph (Fin n) => ∀ v, d ≤ (G.degree v : ℝ)) := by
    funext G
    apply propext
    constructor
    · intro h v
      obtain ⟨i,hi,hv⟩ := covers v
      exact h i hi v hv
    · exact fun h _ _ v _ => h v
  simpa only [eq] using density_family t (fun i => blockTest d (S i)) good

end Green91BlockHarris
end

section
/- Exact conditional product of external binomial tail counts for all vertices
of a specified block, inside the uniform random graph. -/
namespace Green91BlockTails
open Finset Green91BlockCount Green91BlockHarris
open scoped Classical

noncomputable def binTail (b : ℕ) (d : ℝ) (x : ℕ) : ℕ :=
  ∑ k ∈ range (b+1), if d ≤ ((x+k : ℕ) : ℝ) then b.choose k else 0

noncomputable def ones {B : Type} [Fintype B] (f : B → Bool) : ℕ :=
  (univ.filter fun b => f b = true).card

theorem row_tail {B : Type} [Fintype B] (d : ℝ) (x : ℕ) :
    (univ.filter fun f : B → Bool => d ≤ ((x+ones f : ℕ) : ℝ)).card = binTail (Fintype.card B) d x := by
  classical
  let U := univ.filter (fun s : Finset B => d ≤ ((x+s.card : ℕ) : ℝ))
  have lift : U.card = (univ.filter fun f : B → Bool => d ≤ ((x+ones f : ℕ) : ℝ)).card := by
    apply Finset.card_bijective (boolSets B) (boolSets B).bijective
    intro s
    have one : ones (boolSets B s) = s.card := by
      unfold ones
      have eq : (univ.filter fun b => boolSets B s b = true) = s := by ext; simp [boolSets]
      rw [eq]
    simp only [U,mem_filter,mem_univ,true_and,one]
  rw [← lift]
  have maps (s : Finset B) (_hs : s ∈ U) : s.card ∈ range (Fintype.card B+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (card_le_univ s))
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro k _
  by_cases hk : d ≤ ((x+k : ℕ) : ℝ)
  · rw [if_pos hk]
    have eq : (U.filter fun s => s.card = k) = univ.powersetCard k := by
      ext s
      simp only [U,mem_filter,mem_univ,true_and,mem_powersetCard,subset_univ]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨by simpa only [h] using hk,h⟩
    rw [eq,card_powersetCard,card_univ]
  · rw [if_neg hk]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨hx,he⟩ := mem_filter.mp hs
    exact hk (he ▸ (mem_filter.mp hx).2)

theorem rows_product {A B : Type} [Fintype A] [Fintype B] (d : ℝ) (x : A → ℕ) :
    (univ.filter fun E : A → B → Bool => ∀ a, d ≤ ((x a + row E a : ℕ) : ℝ)).card =
    ∏ a, binTail (Fintype.card B) d (x a) := by
  let T (a : A) := univ.filter fun f : B → Bool => d ≤ ((x a + ones f : ℕ) : ℝ)
  have eq : (univ.filter fun E : A → B → Bool => ∀ a, d ≤ ((x a + row E a : ℕ) : ℝ)) = Fintype.piFinset T := by
    ext E
    simp [Fintype.mem_piFinset,T,ones,row]
  rw [eq,Fintype.card_piFinset]
  exact prod_congr rfl fun a _ => row_tail d (x a)

theorem block_count {A B : Type} [Fintype A] [Fintype B] (d : ℝ) :
    (univ.filter fun K : SimpleGraph (A ⊕ B) => ∀ a, d ≤ (K.degree (.inl a) : ℝ)).card =
      Fintype.card (SimpleGraph B) * ∑ G : SimpleGraph A, ∏ a, binTail (Fintype.card B) d (G.degree a) := by
  let P (E : A → B → Bool) (G : SimpleGraph A) := ∀ a, d ≤ ((G.degree a + row E a : ℕ) : ℝ)
  let T := univ.filter (fun z : (A → B → Bool) × SimpleGraph A × SimpleGraph B => P z.1 z.2.1)
  have eq : T.card = (univ.filter fun K : SimpleGraph (A ⊕ B) => ∀ a, d ≤ (K.degree (.inl a) : ℝ)).card := by
    apply Finset.card_bijective splitEdges.symm splitEdges.symm.bijective
    rintro ⟨E,G,H⟩
    simp only [T,mem_filter,mem_univ,true_and]
    change P E G ↔ ∀ a, d ≤ ((glue E G H).degree (.inl a) : ℝ)
    simp only [P,degree_left]
  rw [← eq]
  unfold T
  rw [card_filter,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  change (∑ E, ∑ G, ∑ _H : SimpleGraph B, if P E G then 1 else 0) = _
  rw [sum_comm]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  congr 1
  apply sum_congr rfl
  intro G _
  rw [← card_filter]
  exact rows_product d (fun a => G.degree a)

end Green91BlockTails
end

section
/- The finite entropy estimate for an actual block of vertices in the uniform graph. -/
namespace Green91BlockEntropy
open Finset Green91BlockCount Green91BlockTails Green91EdgeTilt Green91Proof
open scoped Classical

noncomputable def tailProb (b : ℕ) (d : ℝ) (x : ℕ) : ℝ := (binTail b d x : ℝ) / 2^b

theorem tail_positive {b : ℕ} (d : ℝ) (x : ℕ) (hd : d ≤ b) : 0 < tailProb b d x := by
  have cmp : d ≤ ((x+b : ℕ) : ℝ) := hd.trans (by exact_mod_cast Nat.le_add_left b x)
  have term := single_le_sum (f:=fun k => if d ≤ ((x+k : ℕ) : ℝ) then b.choose k else 0)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self b))
  rw [if_pos cmp,Nat.choose_self] at term
  change 0 < (binTail b d x : ℝ) / _
  apply div_pos _ (by positivity)
  exact_mod_cast (show 0 < binTail b d x from term)

noncomputable def blockProb (A B : Type) [Fintype A] [Fintype B] (d : ℝ) : ℝ :=
  ((univ.filter fun K : SimpleGraph (A ⊕ B) => ∀ a, d ≤ (K.degree (.inl a) : ℝ)).card : ℝ) /
    Fintype.card (SimpleGraph (A ⊕ B))

theorem block_average (A B : Type) [Fintype A] [Fintype B] (d : ℝ) :
    blockProb A B d = (∑ G : SimpleGraph A, ∏ a, tailProb (Fintype.card B) d (G.degree a)) /
      Fintype.card (SimpleGraph A) := by
  have card : Fintype.card (SimpleGraph (A ⊕ B)) =
      (2^Fintype.card B)^Fintype.card A * (Fintype.card (SimpleGraph A) * Fintype.card (SimpleGraph B)) := by
    rw [Fintype.card_congr (splitEdges (A:=A) (B:=B))]
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool]
  have conv (G : SimpleGraph A) : (∏ a, tailProb (Fintype.card B) d (G.degree a)) =
      (∏ a, (binTail (Fintype.card B) d (G.degree a) : ℝ)) / ((2:ℝ)^Fintype.card B)^Fintype.card A := by
    simp only [tailProb,prod_div_distrib,prod_const,card_univ]
  unfold blockProb
  rw [block_count,card]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sum,Nat.cast_prod]
  simp_rw [conv]
  rw [← sum_div]
  have ha : (Fintype.card (SimpleGraph A) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hb : (Fintype.card (SimpleGraph B) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem move_sum {X Y : Type} {a : Fintype X} {b : Fintype Y} (e : X ≃ Y) (f : X → ℝ) (g : Y → ℝ)
    (h : ∀ x, f x = g (e x)) : (∑ x ∈ @univ X a, f x) = ∑ y ∈ @univ Y b, g y := by
  letI : Fintype X := a
  letI : Fintype Y := b
  exact Fintype.sum_equiv e f g h

private theorem card_irrel {X : Type} {a b : Fintype X} : @Fintype.card _ a = @Fintype.card _ b := by
  rw [Subsingleton.elim a b]

set_option maxHeartbeats 450000 in
theorem tilted_block (r : ℕ) (B : Type) [Fintype B] (d q : ℝ) (hq : 0 < q) (hq' : q < 1)
    (hd : d ≤ Fintype.card B) :
    (∑ a : Fin r, ∑ x : NonDiagSym2 r → Bool, mass q x *
      Real.log (tailProb (Fintype.card B) d (((simpleGraphEquivEdgeFn r).symm x).degree a))) -
      (r.choose 2 : ℝ)*binaryKL q (1/2) ≤ Real.log (blockProb (Fin r) B d) := by
  let T (G : SimpleGraph (Fin r)) (a : Fin r) := tailProb (Fintype.card B) d (G.degree a)
  have pos (x : NonDiagSym2 r → Bool) (a : Fin r) : 0 < T ((simpleGraphEquivEdgeFn r).symm x) a :=
    tail_positive d _ hd
  have tilt := uniform_tilt hq hq' _ pos
  rw [card_nonDiagSym2] at tilt
  refine (le_of_eq ?_).trans (tilt.trans_eq ?_)
  · apply congrArg (fun z : ℝ => z - (r.choose 2 : ℝ)*binaryKL q (1/2))
    apply move_sum (Equiv.refl _) _ _
    intro a
    apply move_sum (Equiv.refl _) _ _
    intro x
    rfl
  · apply congrArg Real.log
    rw [block_average]
    apply congrArg₂ (fun u v : ℝ => u/v)
    · apply move_sum (simpleGraphEquivEdgeFn r).symm _ _
      intro x
      rfl
    · exact_mod_cast ((card_simpleGraph r).symm.trans card_irrel)

end Green91BlockEntropy
end

section
/- Reduction of the block entropy bound to a single explicit binomial average. -/
namespace Green91BlockDegreeLaw
open Finset Green91Proof Green91EdgeTilt Green91BinomialDegree Green91BlockEntropy
open scoped Classical

noncomputable def star {r : ℕ} (a : Fin r) : Finset (NonDiagSym2 r) := univ.filter (fun e => a ∈ e.1)

theorem encoded_degree {r : ℕ} (G : SimpleGraph (Fin r)) (a : Fin r) :
    (active (star a) (simpleGraphEquivEdgeFn r G)).card = G.degree a := by
  let f : NonDiagSym2 r ↪ Sym2 (Fin r) := ⟨Subtype.val,Subtype.val_injective⟩
  have eq : (active (star a) (simpleGraphEquivEdgeFn r G)).map f = G.incidenceFinset a := by
    ext e
    rw [mem_map,SimpleGraph.mem_incidenceFinset]
    change _ ↔ e ∈ G.edgeSet ∧ a ∈ e
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨hs,hb⟩ := mem_filter.mp ht
      exact ⟨by simpa [f,simpleGraphEquivEdgeFn] using hb,(mem_filter.mp hs).2⟩
    · intro ⟨he,ha⟩
      have nd : ¬ e.IsDiag := (SimpleGraph.edgeSet_subset_compl_diagSet G) he
      refine ⟨⟨e,nd⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha⟩,?_⟩,rfl⟩
      simpa only [simpleGraphEquivEdgeFn,Equiv.coe_fn_mk,decide_eq_true_eq] using he
  rw [← SimpleGraph.card_incidenceFinset_eq_degree,← eq,card_map]

theorem star_card {r : ℕ} (a : Fin r) : (star a).card = r-1 := by
  let G : SimpleGraph (Fin r) := ⊤
  have eq : active (star a) (simpleGraphEquivEdgeFn r G) = star a := by
    ext e
    have nd : ¬ e.1.IsDiag := e.property
    simp [active,simpleGraphEquivEdgeFn,G,SimpleGraph.edgeSet_top,nd]
  have h := encoded_degree G a
  rw [eq] at h
  rw [h,← SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.neighborFinset_eq_filter]
  trans (univ.erase a).card
  · apply congrArg Finset.card
    ext w
    simp [G,ne_comm]
  · rw [card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin]

theorem degree_law {r : ℕ} (q : ℝ) (a : Fin r) (g : ℕ → ℝ) :
    (∑ x : NonDiagSym2 r → Bool, mass q x * g (((simpleGraphEquivEdgeFn r).symm x).degree a)) =
      binMean (r-1) q g := by
  have deg (x : NonDiagSym2 r → Bool) : (active (star a) x).card = ((simpleGraphEquivEdgeFn r).symm x).degree a := by
    simpa only [Equiv.apply_symm_apply] using encoded_degree ((simpleGraphEquivEdgeFn r).symm x) a
  have eq := subset_binomial q (star a) g
  simp_rw [deg] at eq
  rw [star_card] at eq
  refine Eq.trans ?_ eq
  exact move_sum (Equiv.refl _) _ _ (fun x => rfl)

theorem scalar_tilt (r : ℕ) (B : Type) [Fintype B] (d q : ℝ) (hq : 0 < q) (hq' : q < 1)
    (hd : d ≤ Fintype.card B) :
    (r : ℝ) * binMean (r-1) q (fun k => Real.log (tailProb (Fintype.card B) d k)) -
      (r.choose 2 : ℝ) * binaryKL q (1/2) ≤ Real.log (blockProb (Fin r) B d) := by
  let g (k : ℕ) := Real.log (tailProb (Fintype.card B) d k)
  have eq (a : Fin r) := degree_law q a g
  have h := tilted_block r B d q hq hq' hd
  change (∑ a : Fin r, ∑ x : NonDiagSym2 r → Bool, mass q x * g (((simpleGraphEquivEdgeFn r).symm x).degree a)) - _ ≤ _ at h
  simp_rw [eq] at h
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using h

end Green91BlockDegreeLaw
end

section
-- uses note #903672
-- uses note #903677
/- Seidel switching lemmas by @bioneye, project desk notes #903672 and #903677. -/

namespace Green91.Seidel

open Finset
open scoped Classical symmDiff

/-- Seidel switching with respect to the cut determined by s. -/
noncomputable def toggle {n : ℕ} (s : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    SimpleGraph (Fin n) where
  Adj u v := if (u ∈ s ↔ v ∈ s) then G.Adj u v else ¬ G.Adj u v
  symm := ⟨by
    intro u v
    by_cases hu : u ∈ s <;> by_cases hv : v ∈ s <;>
      simp [hu, hv, G.adj_comm v u]⟩
  loopless := ⟨fun v => by simp⟩

theorem toggle_twice {n : ℕ} (s : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    toggle s (toggle s G) = G := by
  ext u v
  by_cases h : u ∈ s ↔ v ∈ s <;> simp [toggle, h]

theorem toggle_comp {n : ℕ} (s t : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    toggle t (toggle s G) = toggle (s ∆ t) G := by
  ext u v
  by_cases a : u ∈ s <;> by_cases b : v ∈ s <;>
    by_cases c : u ∈ t <;> by_cases d : v ∈ t <;>
    simp [toggle, mem_symmDiff, a, b, c, d]

/-- Every crossing nonedge becomes a neighbour; same-side edges stay unchanged. -/
theorem degree_toggle {n : ℕ} (s : Finset (Fin n)) (G : SimpleGraph (Fin n)) (v : Fin n) :
    ((toggle s G).degree v : ℤ) =
      friendliness G s v + (if v ∈ s then n - s.card else s.card : ℕ) := by
  classical
  have count : (univ.filter fun w : Fin n => ¬(w ∈ s ↔ v ∈ s)).card =
      (if v ∈ s then n - s.card else s.card) := by
    by_cases hv : v ∈ s
    · have eq : (univ.filter fun w : Fin n => ¬(w ∈ s ↔ v ∈ s)) = sᶜ := by
        ext w
        simp [hv]
      rw [eq, card_compl, Fintype.card_fin, if_pos hv]
    · have eq : (univ.filter fun w : Fin n => ¬(w ∈ s ↔ v ∈ s)) = s := by
        ext w
        simp [hv]
      rw [eq, if_neg hv]
  rw [← count, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter, friendliness]
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  by_cases hw : w ∈ s <;> by_cases hv : v ∈ s <;> by_cases he : G.Adj v w <;>
    simp [toggle, hw, hv, he]

/-- At an even bisection, every friendliness threshold becomes the same
minimum-degree threshold in the switched graph. -/
theorem event_even {m : ℕ} (G : SimpleGraph (Fin (2 * m))) (a : ℤ) :
    (∃ s : Finset (Fin (2 * m)), s.card = m ∧ ∀ v, a ≤ friendliness G s v) ↔
      ∃ s : Finset (Fin (2 * m)), s.card = m ∧
        ∀ v, a + m ≤ ((toggle s G).degree v : ℤ) := by
  have eq (s : Finset (Fin (2 * m))) (hs : s.card = m) (v : Fin (2 * m)) :
      ((toggle s G).degree v : ℤ) = friendliness G s v + (m : ℤ) := by
    rw [degree_toggle, hs]
    have hm : 2 * m - m = m := by omega
    simp [hm]
  constructor <;> rintro ⟨s, hs, h⟩ <;> refine ⟨s, hs, fun v => ?_⟩
  · rw [eq s hs v]
    have hv := h v
    omega
  · have hh := h v
    rw [eq s hs v] at hh
    omega

/-- The uniform graph count for two switched events depends on the cuts
only through their symmetric difference. -/
theorem overlap_count {n : ℕ} (s t : Finset (Fin n))
    (P Q : SimpleGraph (Fin n) → Prop) :
    (univ.filter (fun G => P (toggle s G) ∧ Q (toggle t G))).card =
    (univ.filter (fun G => P G ∧ Q (toggle (s ∆ t) G))).card := by
  classical
  have pair (G : SimpleGraph (Fin n)) : toggle (s ∆ t) (toggle s G) = toggle t G := by
    rw [← toggle_comp, toggle_twice]
  apply card_bij (fun G _ => toggle s G)
  · intro G hG
    simp only [mem_filter, mem_univ, true_and] at hG ⊢
    simpa only [pair] using hG
  · intro G _ H _ eq
    simpa only [toggle_twice] using congrArg (toggle s) eq
  · intro H hH
    simp only [mem_filter, mem_univ, true_and] at hH
    refine ⟨toggle s H, ?_, toggle_twice s H⟩
    simp only [mem_filter, mem_univ, true_and, toggle_twice, toggle_comp]
    exact hH


end Green91.Seidel
end

section
/- Exact overlap frequencies for oriented balanced bipartitions. -/
namespace Green91Overlap
open Finset
open scoped Classical

abbrev cuts (m : ℕ) := (univ : Finset (Fin (2*m))).powersetCard m

theorem overlap_count {m : ℕ} (s : Finset (Fin (2*m))) (hs : s.card = m) (k : ℕ) :
    ((cuts m).filter fun t => (t ∩ s).card = k).card = (m.choose k)^2 := by
  classical
  let L := ((cuts m).filter fun t => (t ∩ s).card = k)
  let A := s.powersetCard k
  let B := sᶜ.powersetCard (m-k)
  have he : L.card = (A ×ˢ B).card := by
    apply Finset.card_bij (fun t _ => (t ∩ s,t \ s))
    · intro t ht
      obtain ⟨hb,hk⟩ := mem_filter.mp ht
      have htc := (mem_powersetCard.mp hb).2
      have hkc := card_sdiff_add_card_inter t s
      apply mem_product.mpr
      refine ⟨mem_powersetCard.mpr ⟨inter_subset_right,hk⟩,
        mem_powersetCard.mpr ⟨?_,by change (t \ s).card = m-k; omega⟩⟩
      intro x hx
      exact mem_compl.mpr (mem_sdiff.mp hx).2
    · intro t _ u _ h
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      ext x
      by_cases hxs : x ∈ s
      · simpa only [mem_inter,hxs,and_true] using (Finset.ext_iff.mp h₁ x)
      · simpa only [mem_sdiff,hxs,not_false_eq_true,and_true] using (Finset.ext_iff.mp h₂ x)
    · rintro ⟨a,b⟩ hab
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      obtain ⟨has,hak⟩ := mem_powersetCard.mp ha
      obtain ⟨hbs,hbk⟩ := mem_powersetCard.mp hb
      have disj : Disjoint a b := disjoint_left.mpr fun x hx hy => (mem_compl.mp (hbs hy)) (has hx)
      have left : (a ∪ b) ∩ s = a := by
        ext x
        simp only [mem_inter,mem_union]
        exact ⟨fun ⟨hx,hsx⟩ => hx.elim id fun hb' => False.elim ((mem_compl.mp (hbs hb')) hsx),
          fun hx => ⟨Or.inl hx,has hx⟩⟩
      have right : (a ∪ b) \ s = b := by
        ext x
        simp only [mem_sdiff,mem_union]
        exact ⟨fun ⟨hx,hsx⟩ => hx.elim (fun ha' => False.elim (hsx (has ha'))) id,
          fun hx => ⟨Or.inr hx,mem_compl.mp (hbs hx)⟩⟩
      have hkm := card_le_card has
      refine ⟨a ∪ b,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,by rw [left,hak]⟩,
        Prod.ext left right⟩
      rw [card_union_of_disjoint disj,hak,hbk]
      omega
  change L.card = _
  rw [he,card_product,card_powersetCard,card_powersetCard,card_compl,Fintype.card_fin,hs]
  have hdiff : 2*m-m=m := by omega
  rw [hdiff,pow_two]
  by_cases hk : k ≤ m
  · rw [Nat.choose_symm hk]
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < k),zero_mul,zero_mul]

/-- Summing a quantity depending only on the overlap with a fixed cut. -/
theorem sum_overlap {m : ℕ} (s : Finset (Fin (2*m))) (hs : s.card = m) (q : ℕ → ℝ) :
    (∑ t ∈ cuts m, q (t ∩ s).card) =
      ∑ k ∈ range (m+1), (m.choose k : ℝ)^2 * q k := by
  classical
  have maps (t : Finset (Fin (2*m))) (_ht : t ∈ cuts m) : (t ∩ s).card ∈ range (m+1) :=
    mem_range.mpr (by have := card_le_card (inter_subset_right (s₁:=t) (s₂:=s)); omega)
  rw [← sum_fiberwise_of_maps_to' maps q]
  apply sum_congr rfl
  intro k _
  rw [sum_const, nsmul_eq_mul, overlap_count s hs k, Nat.cast_pow]

end Green91Overlap
end

section
/- Relabeling two balanced subsets by matching their four membership regions. -/
namespace Green91CutOrbit
open Finset Green91
open scoped Classical

private def bits {α : Type*} [DecidableEq α] (s t : Finset α) (x : α) : Bool × Bool :=
  (decide (x ∈ s),decide (x ∈ t))

private def cell {α : Type*} [DecidableEq α] [Fintype α] (s t : Finset α) : Bool × Bool → Finset α
  | (false,false) => (s ∪ t)ᶜ
  | (false,true) => t \ s
  | (true,false) => s \ t
  | (true,true) => s ∩ t

private lemma cell_spec {α : Type*} [DecidableEq α] [Fintype α] (s t : Finset α)
    (b : Bool × Bool) (x : α) : x ∈ cell s t b ↔ bits s t x = b := by
  rcases b with ⟨i,j⟩
  cases i <;> cases j <;> simp [cell,bits,Prod.ext_iff,and_comm]

theorem relabel_cuts {m : ℕ} (a b s t : Finset (Fin (2*m)))
    (ha : a.card = m) (hb : b.card = m) (hs : s.card = m) (ht : t.card = m)
    (hk : (a ∩ b).card = (s ∩ t).card) :
    ∃ e : Equiv.Perm (Fin (2*m)), (∀ v, v ∈ a ↔ e v ∈ s) ∧ (∀ v, v ∈ b ↔ e v ∈ t) := by
  classical
  have counts (c : Bool × Bool) : (cell a b c).card = (cell s t c).card := by
    rcases c with ⟨i,j⟩
    cases i <;> cases j
    · simp only [cell, card_compl, Fintype.card_fin]
      have := card_union_add_card_inter a b
      have := card_union_add_card_inter s t
      omega
    · change (b \ a).card = (t \ s).card
      have h₁ := card_sdiff_add_card_inter b a
      have h₂ := card_sdiff_add_card_inter t s
      rw [inter_comm b a] at h₁
      rw [inter_comm t s] at h₂
      omega
    · change (a \ b).card = (s \ t).card
      have := card_sdiff_add_card_inter a b
      have := card_sdiff_add_card_inter s t
      omega
    · exact hk
  let f (c : Bool × Bool) : {v // bits a b v = c} ≃ {v // bits s t v = c} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_of_subtype _ (cell_spec a b c), Fintype.card_of_subtype _ (cell_spec s t c)]
      exact counts c)
  let e := Equiv.ofFiberEquiv f
  have eqb (v) : bits s t (e v) = bits a b v := Equiv.ofFiberEquiv_map f v
  refine ⟨e,fun v => ?_,fun v => ?_⟩
  · have eq := congrArg Prod.fst (eqb v)
    simpa [bits,eq_iff_iff] using eq.symm
  · have eq := congrArg Prod.snd (eqb v)
    simpa [bits,eq_iff_iff] using eq.symm

private def graphEquiv {n : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm (SimpleGraph (Fin n)) where
  toFun G := G.comap e.symm
  invFun G := G.comap e
  left_inv G := by ext x y; simp
  right_inv G := by ext x y; simp

theorem friendliness_relabel {n : ℕ} (G : SimpleGraph (Fin n)) (e : Equiv.Perm (Fin n))
    (s t : Finset (Fin n)) (h : ∀ v, v ∈ s ↔ e v ∈ t) (v : Fin n) :
    friendliness G s v = friendliness (G.comap e.symm) t (e v) := by
  classical
  unfold friendliness
  congr 2
  all_goals
    apply Finset.card_bijective e e.bijective
    intro w
    simp [h]

theorem joint_count_congr {m : ℕ} (a b s t : Finset (Fin (2*m)))
    (ha : a.card = m) (hb : b.card = m) (hs : s.card = m) (ht : t.card = m)
    (hk : (a ∩ b).card = (s ∩ t).card) (h : ℝ) :
    (univ.filter fun G : SimpleGraph (Fin (2*m)) =>
      (∀ v, h ≤ (friendliness G a v : ℝ)) ∧ ∀ v, h ≤ (friendliness G b v : ℝ)).card =
    (univ.filter fun G : SimpleGraph (Fin (2*m)) =>
      (∀ v, h ≤ (friendliness G s v : ℝ)) ∧ ∀ v, h ≤ (friendliness G t v : ℝ)).card := by
  classical
  obtain ⟨e,ea,eb⟩ := relabel_cuts a b s t ha hb hs ht hk
  apply Finset.card_bijective (graphEquiv e) (graphEquiv e).bijective
  intro G
  simp only [mem_filter,mem_univ,true_and]
  have tr (p q : Finset (Fin (2*m))) (hp : ∀ v, v ∈ p ↔ e v ∈ q) :
      (∀ v, h ≤ (friendliness G p v : ℝ)) ↔ ∀ v, h ≤ (friendliness (graphEquiv e G) q v : ℝ) := by
    constructor
    · intro H w
      obtain ⟨v,rfl⟩ := e.surjective w
      change h ≤ (friendliness (G.comap e.symm) q (e v) : ℝ)
      rw [← friendliness_relabel G e p q hp v]
      exact H v
    · intro H v
      rw [friendliness_relabel G e p q hp v]
      exact H (e v)
  exact and_congr (tr a s ea) (tr b t eb)

end Green91CutOrbit
end

section
/- Exact first and second moments for balanced cuts in uniform random graphs. -/
namespace Green91CutMoments
open Finset Green91 Green91Overlap
open scoped Classical
abbrev V (m : ℕ) := Fin (2*m)
abbrev Graph (m : ℕ) := SimpleGraph (V m)

def qualifies {m : ℕ} (h : ℝ) (G : Graph m) (s : Finset (V m)) : Prop :=
  ∀ v, h ≤ (friendliness G s v : ℝ)

noncomputable def count {m : ℕ} (h : ℝ) (G : Graph m) : ℕ :=
  ((cuts m).filter (qualifies h G)).card

noncomputable def joint {m : ℕ} (h : ℝ) (s t : Finset (V m)) : ℕ :=
  (univ.filter fun G : Graph m => qualifies h G s ∧ qualifies h G t).card

private theorem cuts_nonempty (m : ℕ) : (cuts m).Nonempty :=
  powersetCard_nonempty.mpr (by simp; omega)

noncomputable def base (m : ℕ) := (cuts_nonempty m).choose

theorem base_card (m : ℕ) : (base m).card = m := (mem_powersetCard.mp (cuts_nonempty m).choose_spec).2

private theorem have_mate {m k : ℕ} (hk : k ≤ m) :
    (((cuts m).filter fun t => (t ∩ base m).card = k)).Nonempty := by
  apply card_pos.mp
  rw [overlap_count _ (base_card _) k]
  exact pow_pos (Nat.choose_pos hk) _

noncomputable def mate (m k : ℕ) : Finset (V m) := if h : k ≤ m then (have_mate h).choose else base m

theorem mate_spec {m k : ℕ} (hk : k ≤ m) :
    (mate m k).card = m ∧ (mate m k ∩ base m).card = k := by
  rw [mate,dif_pos hk]
  obtain ⟨hb,hi⟩ := mem_filter.mp (have_mate hk).choose_spec
  exact ⟨(mem_powersetCard.mp hb).2,hi⟩

noncomputable def single (m : ℕ) (h : ℝ) := joint h (base m) (base m)
noncomputable def pair (m : ℕ) (h : ℝ) (k : ℕ) := joint h (mate m k) (base m)
noncomputable def weight {m : ℕ} (h : ℝ) (G : Graph m) (s : Finset (V m)) : ℝ :=
  if qualifies h G s then 1 else 0

private theorem count_sum {m} (h : ℝ) (G : Graph m) :
    (count h G : ℝ) = ∑ s ∈ cuts m, weight h G s := by
  simp only [count,weight,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

private theorem weight_joint {m} (h : ℝ) (s t : Finset (V m)) :
    (∑ G : Graph m, weight h G s * weight h G t) = (joint h s t : ℝ) := by
  unfold joint
  rw [Finset.card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro G _
  by_cases a : qualifies h G s <;> by_cases b : qualifies h G t <;> simp [weight,a,b]

private theorem joint_raw {m} (h : ℝ) (s t : Finset (V m)) : joint h s t =
    (univ.filter fun G : Graph m => (∀ v, h ≤ (friendliness G s v : ℝ)) ∧ ∀ v, h ≤ (friendliness G t v : ℝ)).card := by
  classical
  unfold joint
  congr 1
  ext G
  constructor <;> intro hG <;> exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hG).2⟩

theorem joint_eq_pair {m} (h : ℝ) {s t : Finset (V m)} (hs : s ∈ cuts m) (ht : t ∈ cuts m) :
    joint h t s = pair m h (t ∩ s).card := by
  have sm := (mem_powersetCard.mp hs).2
  have tm := (mem_powersetCard.mp ht).2
  have hk : (t ∩ s).card ≤ m := (card_le_card inter_subset_right).trans_eq sm
  obtain ⟨hm,hi⟩ := mate_spec hk
  unfold pair
  rw [joint_raw,joint_raw]
  exact Green91CutOrbit.joint_count_congr _ _ _ _ tm sm hm (base_card m) hi.symm h

theorem first_moment (m : ℕ) (h : ℝ) :
    (∑ G : Graph m, (count h G : ℝ)) = ((2*m).choose m : ℝ) * single m h := by
  simp_rw [count_sum]
  rw [Finset.sum_comm]
  have same (s : Finset (V m)) (hs : s ∈ cuts m) : (∑ G : Graph m, weight h G s) = (single m h : ℝ) := by
    have hc := (mem_powersetCard.mp hs).2
    have eq := Green91CutOrbit.joint_count_congr s s (base m) (base m) hc hc (base_card m) (base_card m)
      (by simp [hc,base_card]) h
    calc
      _ = ∑ G : Graph m, weight h G s * weight h G s := by
        apply sum_congr rfl
        intro G _
        by_cases H : qualifies h G s <;> simp [weight,H]
      _ = _ := by
        rw [weight_joint,single,joint_raw,joint_raw]
        exact_mod_cast eq
  rw [sum_congr rfl same, sum_const,nsmul_eq_mul]
  simp [cuts]

noncomputable def overlapSum (m : ℕ) (h : ℝ) : ℝ :=
  ∑ k ∈ range (m+1), (m.choose k : ℝ)^2 * pair m h k

theorem second_moment (m : ℕ) (h : ℝ) :
    (∑ G : Graph m, (count h G : ℝ)^2) = ((2*m).choose m : ℝ) * overlapSum m h := by
  have expand (G : Graph m) : (count h G : ℝ)^2 =
      ∑ s ∈ cuts m, ∑ t ∈ cuts m, weight h G t * weight h G s := by
    rw [count_sum,pow_two,Finset.mul_sum]
    apply sum_congr rfl
    intro s _
    rw [Finset.sum_mul]
  simp_rw [expand]
  rw [Finset.sum_comm]
  have block (s : Finset (V m)) (hs : s ∈ cuts m) :
      (∑ G : Graph m, ∑ t ∈ cuts m, weight h G t * weight h G s) = overlapSum m h := by
    rw [Finset.sum_comm]
    simp_rw [weight_joint]
    calc
      _ = ∑ t ∈ cuts m, (pair m h (t ∩ s).card : ℝ) :=
        sum_congr rfl fun t ht => congrArg (fun n : ℕ => (n : ℝ)) (joint_eq_pair h hs ht)
      _ = _ := sum_overlap s (mem_powersetCard.mp hs).2 fun k => (pair m h k : ℝ)
  rw [sum_congr rfl block,sum_const,nsmul_eq_mul]
  simp [cuts]

noncomputable def hits (m : ℕ) (h : ℝ) : Finset (Graph m) :=
  univ.filter fun G => 0 < count h G

theorem finite_second_moment_bound (m : ℕ) (h : ℝ) :
    ((2*m).choose m : ℝ) * (single m h : ℝ)^2 ≤ ((hits m h).card : ℝ) * overlapSum m h := by
  classical
  have H := sq_sum_le_card_mul_sum_sq (s:=hits m h) (f:=fun G : Graph m => (count h G : ℝ))
  have hs₁ : (∑ G ∈ hits m h, (count h G : ℝ)) = ∑ G : Graph m, (count h G : ℝ) := by
    apply Finset.sum_filter_of_ne
    intro G _ nz
    by_contra hn
    simp [Nat.eq_zero_of_not_pos hn] at nz
  have hs₂ : (∑ G ∈ hits m h, (count h G : ℝ)^2) = ∑ G : Graph m, (count h G : ℝ)^2 := by
    apply Finset.sum_filter_of_ne
    intro G _ nz
    by_contra hn
    simp [Nat.eq_zero_of_not_pos hn] at nz
  rw [hs₁,hs₂,first_moment,second_moment] at H
  let B : ℝ := (2*m).choose m
  have bpos : 0 < B := by dsimp [B]; exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega)
  apply le_of_mul_le_mul_left (a:=B) _ bpos
  calc
    B * (B * (single m h : ℝ)^2) = (B * single m h)^2 := by ring
    _ ≤ _ := H
    _ = _ := by ring

end Green91CutMoments
end

section
/- Exact expression for a joint friendliness count conditional on the crossing
edges. The Seidel-switching input is due to @bioneye (notes #903672, #903677). -/
namespace Green91JointDegreeCount
open Finset Green91 Green91.Seidel Green91CutMoments Green91BlockCount
open scoped Classical symmDiff

private theorem switched_event {m : ℕ} (h : ℝ) (s : Finset (V m)) (hs : s.card = m) (G : Graph m) :
    qualifies h G s ↔ ∀ v, h+m ≤ ((toggle s G).degree v : ℝ) := by
  apply forall_congr' fun v => ?_
  have eq := degree_toggle s G v
  rw [hs] at eq
  have two : 2*m-m=m := by omega
  simp only [two,ite_self] at eq
  have realEq : ((toggle s G).degree v : ℝ) = (friendliness G s v : ℝ) + m := by exact_mod_cast eq
  rw [realEq]
  exact (add_le_add_iff_right _).symm

theorem joint_as_degrees {m : ℕ} (h : ℝ) (s t : Finset (V m)) (hs : s.card = m) (ht : t.card = m) :
    joint h s t = (univ.filter fun G : Graph m =>
      (∀ v, h+m ≤ (G.degree v : ℝ)) ∧ ∀ v, h+m ≤ ((toggle (s ∆ t) G).degree v : ℝ)).card := by
  classical
  let P (G : Graph m) := ∀ v, h+m ≤ (G.degree v : ℝ)
  trans (univ.filter fun G : Graph m => P (toggle s G) ∧ P (toggle t G)).card
  · unfold joint
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro G _
    exact and_congr (switched_event h s hs G) (switched_event h t ht G)
  · have eq := overlap_count s t P P
    refine Eq.trans ?_ (Eq.trans eq ?_)
    all_goals
      apply congrArg Finset.card
      ext G
      simp only [mem_filter,mem_univ,true_and,P]

theorem single_as_degree_count (m : ℕ) (h : ℝ) :
    single m h = degreeCount (fun _ : V m => h+m) := by
  unfold single
  rw [joint_as_degrees h (base m) (base m) (base_card m) (base_card m)]
  have untoggle (G : Graph m) : toggle ((base m) ∆ (base m)) G = G := by
    ext x y
    simp [toggle]
  unfold degreeCount
  apply congrArg Finset.card
  ext G
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · exact And.left
  · intro good
    refine ⟨good,?_⟩
    have eq := untoggle G
    have conv (K : Graph m) (v : V m) : K.degree v = (univ.filter fun w => K.Adj v w).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.neighborFinset_eq_filter]
    intro v
    have g := good v
    simp only [conv] at g ⊢
    simpa only [eq] using g

noncomputable def pull {X Y : Type} (e : X ≃ Y) : SimpleGraph Y ≃ SimpleGraph X where
  toFun G := G.comap e
  invFun K := K.comap e.symm
  left_inv G := by ext a b; simp
  right_inv K := by ext a b; simp

private theorem degree_comap {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (G : SimpleGraph Y) (v : X) : (G.comap e).degree v = G.degree (e v) := by
  classical
  simp only [← SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.neighborFinset_eq_filter]
  apply Finset.card_bijective e e.bijective
  intro w
  simp

private theorem all_degrees {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (d : ℝ) (G : SimpleGraph Y) : (∀ y, d ≤ (G.degree y : ℝ)) ↔ ∀ x, d ≤ ((G.comap e).degree x : ℝ) := by
  simp only [degree_comap]
  exact e.surjective.forall

private theorem switch_matrix {n : ℕ} {A B : Type} [Fintype A] [Fintype B]
    (D : Finset (Fin n)) (e : A ⊕ B ≃ Fin n) (ha : ∀ a, e (.inl a) ∈ D) (hb : ∀ b, e (.inr b) ∉ D)
    (G : SimpleGraph (Fin n)) :
    (toggle D G).comap e = glue (invert (splitEdges (G.comap e)).1)
      (splitEdges (G.comap e)).2.1 (splitEdges (G.comap e)).2.2 := by
  ext x y
  cases x <;> cases y <;> simp [toggle,splitEdges,glue,invert,ha,hb,SimpleGraph.adj_comm]

private theorem same_degree_condition {X : Type} (d : ℝ) {G H : SimpleGraph X} (eq : G = H)
    {i : (x : X) → Fintype (G.neighborSet x)} {j : (x : X) → Fintype (H.neighborSet x)} :
    (∀ x, d ≤ (@SimpleGraph.degree _ G x (i x) : ℝ)) ↔
      ∀ x, d ≤ (@SimpleGraph.degree _ H x (j x) : ℝ) := by
  subst H
  rw [Subsingleton.elim i j]

theorem joint_matrix_sum {m : ℕ} {A B : Type} [Fintype A] [Fintype B]
    (h : ℝ) (s t : Finset (V m)) (hs : s.card = m) (ht : t.card = m)
    (e : A ⊕ B ≃ V m) (ha : ∀ a, e (.inl a) ∈ s ∆ t) (hb : ∀ b, e (.inr b) ∉ s ∆ t) :
    joint h s t = ∑ E : A → B → Bool,
      degreeCount (fun a => threshold (h+m) (Fintype.card B) (row E a)) *
      degreeCount (fun b => threshold (h+m) (Fintype.card A) (col E b)) := by
  rw [joint_as_degrees h s t hs ht,← Green91BlockCount.count_split (A:=A) (B:=B) (h+m)]
  apply Finset.card_bijective (pull e) (pull e).bijective
  intro G
  let K := G.comap e
  have eq₁ : glue (splitEdges K).1 (splitEdges K).2.1 (splitEdges K).2.2 = K := splitEdges.symm_apply_apply K
  have eq₂ := switch_matrix (s ∆ t) e ha hb G
  simp only [mem_filter,mem_univ,true_and]
  change _ ↔ (∀ v, h+m ≤ ((glue (splitEdges K).1 (splitEdges K).2.1 (splitEdges K).2.2).degree v : ℝ)) ∧ _
  apply and_congr
  · exact (same_degree_condition _ (rfl : G = G)).trans
      ((all_degrees e (h+m) G).trans (same_degree_condition _ eq₁.symm))
  · exact (same_degree_condition _ (rfl : toggle (s ∆ t) G = _)).trans
      ((all_degrees e (h+m) (toggle (s ∆ t) G)).trans (same_degree_condition _ eq₂))

/-- Canonical vertex coordinates for applying the matrix sum without a choice of ordering. -/
def partEquiv {n : ℕ} (D : Finset (Fin n)) :
    ({v : Fin n // v ∈ D} ⊕ {v : Fin n // v ∉ D}) ≃ Fin n := Equiv.sumCompl (fun v => v ∈ D)

theorem part_sizes {m : ℕ} (s t : Finset (V m)) (hs : s.card = m) (ht : t.card = m) :
    (s ∆ t).card = 2 * (m - (s ∩ t).card) ∧ (s ∆ t)ᶜ.card = 2 * (s ∩ t).card := by
  classical
  have split : s ∆ t = (s \ t) ∪ (t \ s) := by
    ext x
    simp only [mem_symmDiff,mem_union,mem_sdiff]
  have disj : Disjoint (s \ t) (t \ s) := disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  have p := card_sdiff_add_card_inter s t
  have q := card_sdiff_add_card_inter t s
  rw [inter_comm t s] at q
  rw [card_compl,Fintype.card_fin,split,card_union_of_disjoint disj]
  omega

end Green91JointDegreeCount
end

section
/- A finite first-moment lower bound for any cover of the vertex set. Every
factor uses only the block sizes and one explicit binomial average. -/
namespace Green91CoverEntropy
open Finset Green91BlockHarris Green91BlockDegreeLaw Green91BlockEntropy Green91EdgeTilt
open Green91BinomialDegree Green91Proof Green91JointDegreeCount
open scoped Classical

private theorem degree_relabel {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (G : SimpleGraph Y) (a : X) :
    (G.comap e).degree a = G.degree (e a) := by
  simp only [← SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.neighborFinset_eq_filter]
  apply Finset.card_bijective e e.bijective
  intro b
  simp

private theorem card_irrel {X : Type} {a b : Fintype X} : @Fintype.card _ a = @Fintype.card _ b := by
  rw [Subsingleton.elim a b]

theorem coordinates {n : ℕ} (s : Finset (Fin n)) (d : ℝ) :
    density (blockTest d s) = blockProb (Fin s.card) (Fin (n-s.card)) d := by
  let B := {v : Fin n // v ∉ s}
  have cb : Fintype.card B = n - s.card := by
    rw [Fintype.card_of_subtype sᶜ (fun _ => mem_compl),card_compl,Fintype.card_fin]
  let eb : B ≃ Fin (n-s.card) := Fintype.equivFinOfCardEq cb
  let e : Fin s.card ⊕ Fin (n-s.card) ≃ Fin n :=
    (Equiv.sumCongr s.equivFin.symm eb.symm).trans (Equiv.sumCompl (fun v => v ∈ s))
  have in_s (a : Fin s.card) : e (.inl a) ∈ s := (s.equivFin.symm a).property
  have hits (v : Fin n) (hv : v ∈ s) : ∃ a : Fin s.card, e (.inl a) = v := by
    refine ⟨s.equivFin ⟨v,hv⟩,?_⟩
    change ↑(s.equivFin.symm (s.equivFin ⟨v,hv⟩)) = v
    rw [Equiv.symm_apply_apply]
  unfold density blockProb
  apply congrArg₂ (fun x y : ℝ => x / y)
  · apply congrArg (fun z : ℕ => (z : ℝ))
    apply Finset.card_bijective (pull e) (pull e).bijective
    intro G
    simp only [mem_filter,mem_univ,true_and]
    change blockTest d s G ↔ ∀ a : Fin s.card, d ≤ ((G.comap e).degree (.inl a) : ℝ)
    simp only [degree_relabel]
    constructor
    · exact fun hg a => hg (e (.inl a)) (in_s a)
    · intro hg v hv
      obtain ⟨a,rfl⟩ := hits v hv
      exact hg a
  · have eq := Fintype.card_congr (pull e)
    exact_mod_cast ((card_simpleGraph n).symm.trans (card_irrel.trans (eq.trans card_irrel)))

noncomputable def score (n r : ℕ) (d q : ℝ) : ℝ :=
  (r : ℝ)*binMean (r-1) q (fun k => Real.log (tailProb (n-r) d k)) -
    (r.choose 2 : ℝ)*binaryKL q (1/2)

private theorem block_pos (A B : Type) [Fintype A] [Fintype B] (d : ℝ) (hd : d ≤ Fintype.card B) :
    0 < blockProb A B d := by
  rw [block_average]
  have den : 0 < Fintype.card (SimpleGraph A) := Fintype.card_pos
  refine div_pos (Finset.sum_pos ?_ univ_nonempty) (Nat.cast_pos.mpr den)
  intro G _
  exact prod_pos fun a _ => tail_positive d (G.degree a) hd

theorem one_block {n : ℕ} (s : Finset (Fin n)) (d q : ℝ) (hq : 0 < q) (hq' : q < 1)
    (hd : d ≤ ((n-s.card : ℕ) : ℝ)) : Real.exp (score n s.card d q) ≤ density (blockTest d s) := by
  rw [coordinates]
  let b := n-s.card
  have ok : d ≤ Fintype.card (Fin b) := by simpa only [Fintype.card_fin] using hd
  have scalar := scalar_tilt s.card (Fin b) d q hq hq' ok
  have pos := block_pos (Fin s.card) (Fin b) d ok
  rw [← Real.exp_log pos]
  apply Real.exp_le_exp.mpr
  simpa only [score,Fintype.card_fin,b] using scalar

theorem finite_cover_bound {n : ℕ} {I : Type} (t : Finset I) (S : I → Finset (Fin n)) (d q : ℝ)
    (hq : 0 < q) (hq' : q < 1) (hd : ∀ i ∈ t, d ≤ ((n-(S i).card : ℕ) : ℝ))
    (cover : ∀ v, ∃ i ∈ t, v ∈ S i) :
    Real.exp (∑ i ∈ t, score n (S i).card d q) ≤ density (n:=n) (fun G => ∀ v, d ≤ (G.degree v : ℝ)) := by
  rw [Real.exp_sum]
  exact (prod_le_prod (fun _ _ => (Real.exp_pos _).le) (fun i hi => one_block (S i) d q hq hq' (hd i hi))).trans
    (cover_lower t S d cover)

end Green91CoverEntropy
end

section
/- Finite lower bound and complement symmetry for the overlap formulation. -/
namespace Green91CutProbability
open Finset Green91 Green91Overlap Green91CutMoments
open scoped Classical

private def twoCliques {m : ℕ} (s : Finset (V m)) : Graph m where
  Adj v w := v ≠ w ∧ (v ∈ s ↔ w ∈ s)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem clique_margin {m : ℕ} (s : Finset (V m)) (hs : s.card = m) (v : V m) :
    friendliness (twoCliques s) s v = (m-1 : ℕ) := by
  classical
  have adj (x y : V m) : (twoCliques s).Adj x y ↔ x ≠ y ∧ (x ∈ s ↔ y ∈ s) := Iff.rfl
  have none : (univ.filter fun w => (twoCliques s).Adj v w ∧ ¬ (w ∈ s ↔ v ∈ s)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨_,he,hn⟩ := mem_filter.mp hw
    exact hn he.2.symm
  unfold friendliness
  rw [none,card_empty,Nat.cast_zero,sub_zero]
  by_cases hv : v ∈ s
  · have eq : (univ.filter fun w => (twoCliques s).Adj v w ∧ (w ∈ s ↔ v ∈ s)) = s.erase v := by
      ext w
      simp [adj,hv,ne_comm]
    rw [eq,card_erase_of_mem hv,hs]
  · have hv' := mem_compl.mpr hv
    have eq : (univ.filter fun w => (twoCliques s).Adj v w ∧ (w ∈ s ↔ v ∈ s)) = sᶜ.erase v := by
      ext w
      simp [adj,hv,ne_comm]
    rw [eq,card_erase_of_mem hv',card_compl,Fintype.card_fin,hs]
    congr 1
    omega

theorem single_pos (m : ℕ) (h : ℝ) (hh : h ≤ ((m-1 : ℕ) : ℝ)) : 0 < single m h := by
  apply card_pos.mpr
  have good : qualifies h (twoCliques (base m)) (base m) := by
    intro v
    rw [clique_margin _ (base_card m) v]
    exact_mod_cast hh
  exact ⟨twoCliques (base m),mem_filter.mpr ⟨mem_univ _,good,good⟩⟩

private theorem hit_event (m : ℕ) (h : ℝ) : hits m h = univ.filter (fun G : Graph m =>
    ∃ s : Finset (V m), s.card = m ∧ ∀ v, h ≤ (friendliness G s v : ℝ)) := by
  classical
  ext G
  simp [hits,count,cuts,card_pos,Finset.Nonempty,qualifies]

theorem probability_of_overlap_bound (m : ℕ) (h C : ℝ) (hc : 0 < C)
    (hp : 0 < single m h)
    (bound : (2 : ℝ)^((2*m).choose 2) * overlapSum m h ≤
      C * ((2*m).choose m : ℝ) * (single m h : ℝ)^2) :
    ENNReal.ofReal C⁻¹ ≤ prob (2*m) (fun G =>
      ∃ s : Finset (V m), s.card = m ∧ ∀ v, h ≤ (friendliness G s v : ℝ)) := by
  let D : ℝ := 2^((2*m).choose 2)
  let A : ℝ := ((2*m).choose m : ℝ) * (single m h : ℝ)^2
  have ap : 0 < A := by
    dsimp only [A]
    exact mul_pos (by exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega))
      (pow_pos (by exact_mod_cast hp) _)
  have dp : 0 < D := by dsimp [D]; positivity
  have hb : D * overlapSum m h ≤ C * A := by simpa [D,A,mul_assoc] using bound
  have cs : A ≤ ((hits m h).card : ℝ) * overlapSum m h := finite_second_moment_bound m h
  have scaled := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (hits m h).card)
  have out : D ≤ ((hits m h).card : ℝ) * C := by
    apply le_of_mul_le_mul_right (a:=A) _ ap
    calc
      D * A ≤ D * (((hits m h).card : ℝ) * overlapSum m h) := mul_le_mul_of_nonneg_left cs dp.le
      _ = ((hits m h).card : ℝ) * (D * overlapSum m h) := by ring
      _ ≤ _ := scaled
      _ = _ := by ring
  rw [Green91Proof.prob_eq_ofReal_card_div]
  apply ENNReal.ofReal_le_ofReal
  calc
    C⁻¹ ≤ ((hits m h).card : ℝ) / D := by
      rw [le_div_iff₀ dp,← div_eq_inv_mul,div_le_iff₀ hc]
      exact out
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ dp.le
      apply Nat.cast_le.mpr
      apply card_le_card
      rw [hit_event]
      exact Eq.le (@Finset.filter_congr_decidable _ _ _ _ (fun _ => Classical.propDecidable _))

theorem probability_of_strict_overlap_bound (m : ℕ) (h C : ℝ) (hc : 0 < C)
    (bound : (2 : ℝ)^((2*m).choose 2) * overlapSum m h <
      C * ((2*m).choose m : ℝ) * (single m h : ℝ)^2) :
    ENNReal.ofReal C⁻¹ ≤ prob (2*m) (fun G =>
      ∃ s : Finset (V m), s.card = m ∧ ∀ v, h ≤ (friendliness G s v : ℝ)) := by
  apply probability_of_overlap_bound m h C hc _ bound.le
  by_contra hn
  have z := Nat.eq_zero_of_not_pos hn
  have nonneg : 0 ≤ (2 : ℝ)^((2*m).choose 2) * overlapSum m h := by
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  rw [z,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at bound
  exact (not_lt_of_ge nonneg) bound

theorem pair_reflect {m k : ℕ} (h : ℝ) (hk : k ≤ m) : pair m h (m-k) = pair m h k := by
  classical
  let s := mate m k
  let b := base m
  have sm : s.card = m := (mate_spec hk).1
  have bm : b.card = m := base_card m
  have bs : b ∈ cuts m := mem_powersetCard.mpr ⟨subset_univ _,bm⟩
  have cs : sᶜ ∈ cuts m := mem_powersetCard.mpr ⟨subset_univ _, by rw [card_compl,Fintype.card_fin,sm]; omega⟩
  have hi : (sᶜ ∩ b).card = m-k := by
    rw [inter_comm,← sdiff_eq_inter_compl]
    have aux := card_sdiff_add_card_inter b s
    rw [inter_comm b s,show (s ∩ b).card = k from (mate_spec hk).2,bm] at aux
    omega
  have eq := joint_eq_pair h bs cs
  rw [hi] at eq
  rw [← eq]
  change joint h sᶜ b = joint h s b
  unfold joint
  congr 1
  ext G
  have fr (v : V m) : friendliness G sᶜ v = friendliness G s v := by
    have same (w : V m) : ((w ∈ sᶜ ↔ v ∈ sᶜ) ↔ (w ∈ s ↔ v ∈ s)) := by
      simp only [mem_compl]
      tauto
    simp only [friendliness,same]
  have same : qualifies h G sᶜ ↔ qualifies h G s := by simp only [qualifies,fr]
  constructor <;> intro H
  · obtain ⟨_,a,c⟩ := mem_filter.mp H
    exact mem_filter.mpr ⟨mem_univ _,same.mp a,c⟩
  · obtain ⟨_,a,c⟩ := mem_filter.mp H
    exact mem_filter.mpr ⟨mem_univ _,same.mpr a,c⟩

theorem pair_diagonal (m : ℕ) (h : ℝ) : pair m h m = single m h := by
  have mem : base m ∈ cuts m := mem_powersetCard.mpr ⟨subset_univ _,base_card m⟩
  have eq := joint_eq_pair h mem mem
  rw [inter_self,base_card] at eq
  exact eq.symm

theorem pair_zero (m : ℕ) (h : ℝ) : pair m h 0 = single m h := by
  simpa only [Nat.sub_self] using (pair_reflect h (le_refl m)).trans (pair_diagonal m h)

end Green91CutProbability
end

section
/- Small and nearly full overlap classes in the second moment. -/
namespace Green91CutEndpoints
open Finset Green91CutMoments Green91CutProbability
open scoped Classical

theorem pair_le_single (m : ℕ) (h : ℝ) (k : ℕ) : pair m h k ≤ single m h := by
  apply card_le_card
  intro G hG
  obtain ⟨_,_,hb⟩ := mem_filter.mp hG
  exact mem_filter.mpr ⟨mem_univ _,hb,hb⟩

noncomputable def term (m : ℕ) (h : ℝ) (k : ℕ) : ℝ := (m.choose k : ℝ)^2 * pair m h k

theorem term_reflect {m k : ℕ} (h : ℝ) (hk : k ≤ m) : term m h (m-k) = term m h k := by
  simp only [term,Nat.choose_symm hk,pair_reflect h hk]

theorem term_nonneg (m : ℕ) (h : ℝ) (k : ℕ) : 0 ≤ term m h k :=
  mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem binomial_partial {m r : ℕ} (hr : r ≤ m) {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) :
    (∑ k ∈ range (r+1), (m.choose k : ℝ)) ≤ (1+x)^m / x^r := by
  rw [le_div_iff₀ (pow_pos hx _),sum_mul]
  calc
    _ ≤ ∑ k ∈ range (r+1), (m.choose k : ℝ) * x^k := by
      apply sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.le h1 (by simpa using mem_range.mp hk)) (Nat.cast_nonneg _)
    _ ≤ ∑ k ∈ range (m+1), (m.choose k : ℝ) * x^k := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      intro k _ _
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.le _)
    _ = _ := by
      rw [add_comm 1 x,add_pow]
      apply sum_congr rfl
      intro k _
      simp [mul_comm]

theorem small_overlap {m r : ℕ} (hr : r ≤ m) (h : ℝ) {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) :
    (∑ k ∈ range (r+1), term m h k) ≤ (single m h : ℝ) * ((1+x)^m / x^r)^2 := by
  have H := binomial_partial hr hx h1
  have Hsq : (∑ k ∈ range (r+1), (m.choose k : ℝ)^2) ≤ ((1+x)^m / x^r)^2 := by
    refine (sum_sq_le_sq_sum_of_nonneg (s:=range (r+1)) (f:=fun k => (m.choose k : ℝ)) (fun k _ => Nat.cast_nonneg _)).trans ?_
    exact pow_le_pow_left₀ (sum_nonneg (fun k _ => Nat.cast_nonneg _)) H _
  calc
    _ ≤ ∑ k ∈ range (r+1), (m.choose k : ℝ)^2 * single m h := by
      apply sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (pair_le_single m h k)) (sq_nonneg _)
    _ = (single m h : ℝ) * (∑ k ∈ range (r+1), (m.choose k : ℝ)^2) := by rw [← sum_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left Hsq (Nat.cast_nonneg _)

/-- The cutoff may be chosen so the contribution of the low overlaps grows
more slowly than any prescribed exponential, times the single-cut count. -/
theorem exists_cutoff {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (m r : ℕ), K*r ≤ m → ∀ h : ℝ,
      (∑ k ∈ range (r+1), term m h k) ≤ (single m h : ℝ)*ρ^m := by
  let x := min 1 ((ρ-1)/4)
  have xp : 0 < x := lt_min (by norm_num) (by linarith)
  have x1 : x ≤ 1 := min_le_left _ _
  have xρ : x ≤ (ρ-1)/4 := min_le_right _ _
  let a := (1+x)^2
  have ap : 0 < a := by dsimp [a]; positivity
  have ar : a < ρ := by dsimp [a]; nlinarith [mul_nonneg xp.le (sub_nonneg.mpr x1)]
  let b := ρ/a
  have bp : 1 < b := (one_lt_div ap).mpr ar
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (x⁻¹^2) bp
  refine ⟨k+1,by omega,?_⟩
  intro m r hr h
  have rm : r ≤ m := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hr
  have kbd : x⁻¹^2 ≤ b^(k+1) := hk.le.trans (pow_le_pow_right₀ bp.le (by omega))
  have pbd : (x⁻¹^2)^r ≤ b^m := calc
    _ ≤ (b^(k+1))^r := pow_le_pow_left₀ (sq_nonneg _) kbd _
    _ = b^((k+1)*r) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ bp.le hr
  apply (small_overlap rm h xp x1).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    ((1+x)^m / x^r)^2 = a^m * (x⁻¹^2)^r := by
      dsimp [a]
      rw [div_eq_mul_inv,mul_pow,← inv_pow]
      simp only [← pow_mul,Nat.mul_comm]
    _ ≤ a^m*b^m := mul_le_mul_of_nonneg_left pbd (pow_nonneg ap.le _)
    _ = ρ^m := by rw [← mul_pow]; congr 1; dsimp [b]; field_simp

def endpointSet (m r : ℕ) := range (r+1) ∪ Ico (m-r) (m+1)
noncomputable def endpointSum (m r : ℕ) (h : ℝ) : ℝ := ∑ k ∈ endpointSet m r, term m h k

theorem upper_eq_lower {m r : ℕ} (hr : r ≤ m) (h : ℝ) :
    (∑ k ∈ Ico (m-r) (m+1), term m h k) = ∑ k ∈ range (r+1), term m h k := by
  have reflect := Finset.sum_Ico_reflect (term m h) 0 (n:=m) (m:=r+1) (by omega)
  simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,Nat.Ico_zero_eq_range] at reflect
  rw [← reflect]
  apply sum_congr rfl
  intro k hk
  exact term_reflect h (by have := mem_range.mp hk; omega)

theorem endpoints_le_twice {m r : ℕ} (hr : r ≤ m) (h : ℝ) :
    endpointSum m r h ≤ 2*(∑ k ∈ range (r+1), term m h k) := by
  let L := range (r+1)
  let U := Ico (m-r) (m+1)
  have both := Finset.sum_union_inter (s₁:=L) (s₂:=U) (f:=term m h)
  have hn : 0 ≤ ∑ k ∈ L ∩ U, term m h k := sum_nonneg fun k _ => term_nonneg _ _ _
  have hu : (∑ k ∈ U, term m h k) = ∑ k ∈ L, term m h k := upper_eq_lower hr h
  change (∑ k ∈ L ∪ U, term m h k) ≤ 2*(∑ k ∈ L, term m h k)
  linarith

noncomputable def expectedCuts (m : ℕ) (h : ℝ) : ℝ :=
  ((2*m).choose m : ℝ) * single m h / (2 : ℝ)^((2*m).choose 2)

/-- Exponential growth of the expected number of cuts makes both endpoint
regions negligible relative to the square of the first moment. -/
theorem endpoints_negligible {σ : ℝ} (hσ : 1 < σ) (margin : ℕ → ℝ)
    (growth : ∀ᶠ m : ℕ in Filter.atTop, σ^m ≤ expectedCuts m (margin m)) :
    ∃ K : ℕ, 1 ≤ K ∧ Filter.Tendsto (fun m : ℕ =>
      endpointSum m (m/K) (margin m) / (single m (margin m) : ℝ) / expectedCuts m (margin m))
      Filter.atTop (nhds 0) := by
  obtain ⟨ρ,hρ,hρσ⟩ := exists_between hσ
  obtain ⟨K,hK,cutoff⟩ := exists_cutoff hρ
  refine ⟨K,hK,?_⟩
  have rp : 0 < ρ := by linarith
  have sp : 0 < σ := by linarith
  have ratio := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg rp.le sp.le) ((div_lt_one sp).mpr hρσ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ : ℕ => (0 : ℝ))
    (h:=fun m => 2*(ρ/σ)^m) tendsto_const_nhds (by simpa using ratio.const_mul 2)
  · filter_upwards [growth] with m he
    apply div_nonneg
    · exact div_nonneg (sum_nonneg fun k _ => term_nonneg m (margin m) k) (Nat.cast_nonneg _)
    · exact (pow_pos sp m).le.trans he
  · filter_upwards [growth] with m he
    let F : ℝ := single m (margin m)
    have hcut := cutoff m (m/K) (Nat.mul_div_le m K) (margin m)
    have hm : m/K ≤ m := Nat.div_le_self _ _
    have ht := endpoints_le_twice hm (margin m)
    have H : endpointSum m (m/K) (margin m) ≤ (2*ρ^m)*F := by
      change _ ≤ F*ρ^m at hcut
      nlinarith only [hcut,ht]
    have Fpos : 0 < F := by
      by_contra hn
      have z : F=0 := le_antisymm (le_of_not_gt hn) (Nat.cast_nonneg _)
      change σ^m ≤ (↑((2*m).choose m) * F / (2:ℝ)^((2*m).choose 2)) at he
      simp [z] at he
      exact (not_le_of_gt (pow_pos sp m)) he
    change endpointSum m (m/K) (margin m) / F / expectedCuts m (margin m) ≤ _
    have Epos : 0 < expectedCuts m (margin m) := (pow_pos sp m).trans_le he
    calc
      _ ≤ (2*ρ^m) / expectedCuts m (margin m) :=
        div_le_div_of_nonneg_right ((div_le_iff₀ Fpos).mpr H) Epos.le
      _ ≤ (2*ρ^m) / σ^m := div_le_div_of_nonneg_left (by positivity) (pow_pos sp m) he
      _ = _ := by rw [div_pow]; ring

end Green91CutEndpoints
end

section
/- A uniform equal-size cover, including even orders not divisible by sixteen,
and a lower bound for the actual first moment of high-margin balanced cuts. -/
namespace Green91CutGrowth
open Finset Green91BlockHarris Green91CoverEntropy Green91CutEndpoints Green91CutMoments
open Green91JointDegreeCount Green91BlockCount
open scoped Classical

theorem equal_cover {n k r : ℕ} (hr : 0 < r) (hrn : r ≤ n) (hcap : n ≤ k*r) :
    ∃ S : Fin k → Finset (Fin n), (∀ i, (S i).card = r) ∧ ∀ v, ∃ i, v ∈ S i := by
  let start (i : Fin k) := min (i.val*r) (n-r)
  have bound (i : Fin k) : start i + r ≤ n := by
    have := min_le_right (i.val*r) (n-r)
    dsimp only [start]
    omega
  let emb (i : Fin k) : Fin r ↪ Fin n :=
    ⟨fun j => ⟨start i+j.val, by have := j.isLt; have := bound i; omega⟩,
      by intro a b h; apply Fin.ext; have eq := congrArg Fin.val h; change start i+a.val = start i+b.val at eq; omega⟩
  let S (i : Fin k) := univ.map (emb i)
  refine ⟨S,fun i => by simp [S],?_⟩
  intro v
  let i : Fin k := ⟨v.val/r,(Nat.div_lt_iff_lt_mul hr).mpr (v.isLt.trans_le hcap)⟩
  have lb : start i ≤ v.val := (min_le_left _ _).trans (Nat.div_mul_le_self v.val r)
  have ub : v.val < start i + r := by
    have dv := Nat.mod_add_div v.val r
    rw [Nat.mul_comm r (v.val/r)] at dv
    have rem := Nat.mod_lt v.val hr
    have vn := v.isLt
    dsimp only [start,i]
    by_cases h : v.val/r*r ≤ n-r
    · rw [min_eq_left h]; omega
    · rw [min_eq_right (le_of_not_ge h)]; omega
  let j : Fin r := ⟨v.val-start i,by omega⟩
  refine ⟨i,mem_map.mpr ⟨j,mem_univ _,?_⟩⟩
  apply Fin.ext
  change start i + (v.val-start i) = v.val
  omega

theorem equal_blocks {n k r : ℕ} (d q : ℝ) (hq : 0 < q) (hq' : q < 1)
    (hr : 0 < r) (hrn : r ≤ n) (hcap : n ≤ k*r) (hd : d ≤ ((n-r : ℕ) : ℝ)) :
    Real.exp ((k : ℝ)*score n r d q) ≤ density (n:=n) (fun G => ∀ v, d ≤ (G.degree v : ℝ)) := by
  obtain ⟨S,hS,covers⟩ := equal_cover hr hrn hcap
  have h := finite_cover_bound (univ : Finset (Fin k)) S d q hq hq'
    (fun i _ => by simpa only [hS] using hd)
    (fun v => by obtain ⟨i,hi⟩ := covers v; exact ⟨i,mem_univ _,hi⟩)
  simpa only [hS,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using h

theorem expected_lower {m k r : ℕ} (h q : ℝ) (hq : 0 < q) (hq' : q < 1)
    (hr : 0 < r) (hrn : r ≤ 2*m) (hcap : 2*m ≤ k*r) (hd : h+m ≤ ((2*m-r : ℕ) : ℝ)) :
    ((2*m).choose m : ℝ) * Real.exp ((k : ℝ)*score (2*m) r (h+m) q) ≤ expectedCuts m h := by
  have bound := equal_blocks (h+m) q hq hq' hr hrn hcap hd
  have eq : number (n:=2*m) (fun G => ∀ v, h+m ≤ (G.degree v : ℝ)) = single m h := by
    rw [single_as_degree_count]
    unfold number degreeCount
    apply congrArg Finset.card
    ext G
    simp only [mem_filter,mem_univ,true_and]
  unfold expectedCuts
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold density at bound
  rwa [eq] at bound

theorem sixteen_lower {m : ℕ} (hm : 0 < m) (h q : ℝ) (hq : 0 < q) (hq' : q < 1)
    (hd : h+m ≤ ((2*m-(2*m+15)/16 : ℕ) : ℝ)) :
    ((2*m).choose m : ℝ) * Real.exp (16 * score (2*m) ((2*m+15)/16) (h+m) q) ≤ expectedCuts m h := by
  exact expected_lower (k:=16) h q hq hq' (by omega) (by omega) (by omega) hd

end Green91CutGrowth
end

section
/- A global quadratic lower envelope for the logarithm of the Gaussian tail. -/
namespace Green91GaussianTail
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section

private def C := Real.sqrt (2*Real.pi)
private def A := 2/C
private def g (x : ℝ) := Real.exp (-(1/2:ℝ)*x^2)
private theorem cp : 0 < C := Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
private theorem g_int : Integrable g := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)
private theorem xg_int : Integrable (fun x : ℝ => x*g x) := integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)
private theorem g_zero : (∫ x in Ioi (0:ℝ), g x) = C/2 := by
  unfold g
  rw [integral_gaussian_Ioi]
  unfold C
  have : Real.pi/(1/2:ℝ) = 2*Real.pi := by ring
  rw [this]
private theorem g_first : (∫ x in Ioi (0:ℝ), x*g x) = 1 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have h := integral_mul_cexp_neg_mul_sq (b:=(1/2:ℂ)) (by norm_num)
  convert h using 1
  · apply integral_congr_ae
    filter_upwards with x
    unfold g
    push_cast
    ring
  · norm_num

private theorem a_eq : A = Real.sqrt (2/Real.pi) := by
  have cs : C^2=2*Real.pi := Real.sq_sqrt (by positivity)
  have ss := Real.sq_sqrt (div_nonneg (by norm_num : (0:ℝ)≤2) Real.pi_pos.le)
  have sq : A^2 = (Real.sqrt (2/Real.pi))^2 := by
    rw [ss,A,div_pow,cs]
    field_simp
  have ap : 0 ≤ A := div_nonneg (by norm_num) cp.le
  nlinarith [Real.sqrt_nonneg (2/Real.pi)]

private theorem normal_integral (y : ℝ) :
    (gaussianReal 0 1).real (Ici (-y)) = ∫ x in Ioi (0:ℝ), gaussianPDFReal y 1 x := by
  let μ := gaussianReal 0 1
  have he : μ.map (·+y) = gaussianReal y 1 := by simpa [μ] using gaussianReal_map_add_const (μ:=0) (v:=1) y
  have pre : (fun t : ℝ => t+y) ⁻¹' Ici 0 = Ici (-y) := by ext t; simp
  have mass : (gaussianReal y 1) (Ici 0) = μ (Ici (-y)) := by
    rw [← he,Measure.map_apply (by fun_prop) measurableSet_Ici,pre]
  rw [measureReal_def,← show (gaussianReal y 1) (Ici 0) = (gaussianReal 0 1) (Ici (-y)) from mass,
    gaussianReal_apply_eq_integral _ (by norm_num) _,ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg y 1))]
  exact integral_Ici_eq_integral_Ioi

theorem gaussian_lower (y : ℝ) :
    (1/2:ℝ)*Real.exp (Real.sqrt (2/Real.pi)*y-y^2/2) ≤ (gaussianReal 0 1).real (Ici (-y)) := by
  let F := (1/C)*Real.exp (A*y-y^2/2)
  have fp : 0 ≤ F := mul_nonneg (one_div_pos.mpr cp).le (Real.exp_pos _).le
  have point (x : ℝ) : F*((1-A*y)*g x + y*(x*g x)) ≤ gaussianPDFReal y 1 x := by
    have low := Real.add_one_le_exp ((x-A)*y)
    have mul := mul_le_mul_of_nonneg_left low (mul_nonneg fp (Real.exp_pos _).le : 0 ≤ F*g x)
    have eq : F*g x * Real.exp ((x-A)*y) = gaussianPDFReal y 1 x := by
      unfold F g gaussianPDFReal
      simp only [NNReal.coe_one,mul_one]
      rw [mul_assoc,← Real.exp_add, mul_assoc,← Real.exp_add]
      unfold C
      congr 2 <;> ring
    rw [← eq]
    linarith
  have gi := g_int.integrableOn (s:=Ioi (0:ℝ))
  have xi := xg_int.integrableOn (s:=Ioi (0:ℝ))
  have h := integral_mono (((gi.const_mul (1-A*y)).add (xi.const_mul y)).const_mul F)
    (integrable_gaussianPDFReal y 1).integrableOn point
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add (gi.const_mul _) (xi.const_mul _),
    integral_const_mul,integral_const_mul,g_zero,g_first] at h
  rw [normal_integral,← a_eq]
  refine Eq.trans_le ?_ h
  unfold F A
  field_simp [cp.ne']
  <;> ring

end
end Green91GaussianTail
end

section
/- Exact falling-factorial and central moments of the finite binomial average. -/
namespace Green91BinomialMoments
open Finset Green91BinomialDegree
open scoped Classical

def fall : ℕ → ℝ → ℝ
  | 0, _ => 1
  | j+1, x => x * fall j (x-1)

theorem mean_const (n : ℕ) (q c : ℝ) : binMean n q (fun _ => c) = c := by
  have eq : (∑ j ∈ range (n+1), (n.choose j : ℝ) * (q^j*(1-q)^(n-j))) = 1 := by
    calc _ = (q+(1-q))^n := by rw [add_pow]; apply sum_congr rfl; intro j _; ring
         _ = _ := by ring_nf
  unfold binMean
  simp_rw [← mul_assoc]
  simp only [← mul_assoc] at eq
  rw [← sum_mul,eq,one_mul]

theorem mean_add (n : ℕ) (q : ℝ) (f g : ℕ → ℝ) :
    binMean n q (fun k => f k + g k) = binMean n q f + binMean n q g := by
  simp [binMean,mul_add,sum_add_distrib]

theorem mean_scale (n : ℕ) (q c : ℝ) (f : ℕ → ℝ) :
    binMean n q (fun k => c * f k) = c * binMean n q f := by
  unfold binMean
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  ring

theorem size_bias (n : ℕ) (q : ℝ) (f : ℝ → ℝ) :
    binMean (n+1) q (fun k => (k : ℝ) * f ((k : ℝ)-1)) =
      ((n : ℝ)+1)*q*binMean n q (fun k => f k) := by
  unfold binMean
  rw [sum_range_succ',mul_sum]
  simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero,Nat.succ_sub_succ_eq_sub,Nat.cast_succ,add_sub_cancel_right]
  apply sum_congr rfl
  intro k _
  have chooseEq : ((n : ℝ)+1)* n.choose k = ((n+1).choose (k+1) : ℝ)*((k:ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  rw [pow_succ]
  linear_combination -(q^k*(1-q)^(n-k)*q*f k)*chooseEq

theorem fall_moment (j n : ℕ) (q : ℝ) :
    binMean n q (fun k => fall j k) = fall j n * q^j := by
  induction j generalizing n with
  | zero => simp [fall,mean_const]
  | succ j ih =>
    cases n with
    | zero => simp [binMean,fall]
    | succ n =>
      change binMean (n+1) q (fun k => (k : ℝ) * fall j ((k : ℝ)-1)) = _
      rw [size_bias,ih,fall,Nat.cast_succ,add_sub_cancel_right,pow_succ]
      ring

private theorem poly_eval (n : ℕ) (q a b c d e : ℝ) :
    binMean n q (fun k => a + b*fall 1 k + c*fall 2 k + d*fall 3 k + e*fall 4 k) =
    a + b*(fall 1 n*q) + c*(fall 2 n*q^2) + d*(fall 3 n*q^3) + e*(fall 4 n*q^4) := by
  simp only [mean_add,mean_scale,mean_const,fall_moment,pow_one]

theorem mean (n : ℕ) (q : ℝ) : binMean n q (fun k => (k : ℝ)) = n*q := by
  simpa [fall] using fall_moment 1 n q

theorem quadratic (n : ℕ) (q u v : ℝ) :
    binMean n q (fun k => (u*(k : ℝ)+v)^2) = (u*n*q+v)^2 + u^2*n*q*(1-q) := by
  let c := u^2 + 2*u*v
  have eq (k : ℕ) : (u*(k : ℝ)+v)^2 = v^2+c*fall 1 k+u^2*fall 2 k+0*fall 3 k+0*fall 4 k := by
    simp [fall,c]; ring
  simp_rw [eq]
  rw [poly_eval]
  simp [fall,c]
  ring

theorem centered_fourth (n : ℕ) (q : ℝ) :
    binMean n q (fun k => ((k : ℝ)-n*q)^4) =
      3*((n:ℝ)*q*(1-q))^2 + n*q*(1-q)*(1-6*q*(1-q)) := by
  let m := (n : ℝ)*q
  let a := 1-4*m+6*m^2-4*m^3
  let b := 7-12*m+6*m^2
  let c := 6-4*m
  have eq (k : ℕ) : ((k : ℝ)-n*q)^4 = m^4 + a*fall 1 k + b*fall 2 k + c*fall 3 k + 1*fall 4 k := by
    simp [m,a,b,c,fall]; ring
  simp_rw [eq]
  rw [poly_eval]
  simp [m,a,b,c,fall]
  ring

theorem mean_mono {n : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) {f g : ℕ → ℝ}
    (h : ∀ k ≤ n, f k ≤ g k) : binMean n q f ≤ binMean n q g := by
  unfold binMean
  apply sum_le_sum
  intro k hk
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left (h k (Nat.le_of_lt_succ (mem_range.mp hk)))
  exact mul_nonneg (pow_nonneg hq _) (pow_nonneg (sub_nonneg.mpr hq') _)

end Green91BinomialMoments
end

section
/- A uniform lower bound for external binomial log tails. The finite comparison
uses a tilted Bernoulli product and Cauchy–Schwarz. -/
namespace Green91CoarseTail
open Finset Green91BinomialDegree Green91BinomialMoments Green91EdgeTilt Green91BlockTails Green91BlockEntropy
open scoped Classical

noncomputable def hit (d : ℝ) (x k : ℕ) : ℝ := if d ≤ ((x+k : ℕ) : ℝ) then 1 else 0

theorem mass_square (E : Type) [Fintype E] (q : ℝ) :
    (∑ z : E → Bool, (mass q z)^2) = (q^2+(1-q)^2)^Fintype.card E := by
  unfold mass
  simp_rw [← prod_pow]
  rw [← Fintype.prod_sum (fun (_ : E) (b : Bool) => (bit q b)^2)]
  simp [bit]

private theorem tail_change_generic (E : Type) [Fintype E] (d q : ℝ) (x : ℕ) :
    (binMean (Fintype.card E) q (hit d x))^2 ≤ tailProb (Fintype.card E) d x * (1+4*(q-1/2)^2)^(Fintype.card E) := by
  let S := univ.filter (fun z : E → Bool => d ≤ ((x+ones z : ℕ) : ℝ))
  have card : S.card = binTail (Fintype.card E) d x := row_tail (B:=E) d x
  have sm : (∑ z ∈ S, mass q z) = binMean (Fintype.card E) q (hit d x) := by
    have eq := subset_binomial q (univ : Finset (E)) (hit d x)
    rw [card_univ] at eq
    refine Eq.trans ?_ eq
    unfold S
    rw [sum_filter]
    apply move_sum (Equiv.refl _) _ _
    intro z
    change (if d ≤ ((x+ones z : ℕ) : ℝ) then mass q z else 0) = mass q z * (if d ≤ ((x+ones z : ℕ) : ℝ) then 1 else 0)
    split_ifs <;> simp
  have cs := sq_sum_le_card_mul_sum_sq (s:=S) (f:=fun z => mass q z)
  have extSum : (∑ z ∈ S, (mass q z)^2) ≤ ∑ z : E → Bool, (mass q z)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => sq_nonneg _)
  have all := mass_square E q
  have cs' := cs.trans (mul_le_mul_of_nonneg_left (extSum.trans_eq all) (Nat.cast_nonneg _))
  rw [sm,card] at cs'
  have scaled : 1+4*(q-1/2)^2 = 2*(q^2+(1-q)^2) := by ring
  rw [tailProb,scaled,mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  exact cs'

theorem tail_change (b : ℕ) (d q : ℝ) (x : ℕ) :
    (binMean b q (hit d x))^2 ≤ tailProb b d x * (1+4*(q-1/2)^2)^b := by
  simpa only [Fintype.card_fin] using tail_change_generic (Fin b) d q x

theorem tilted_hit {b : ℕ} (hb : 0 < b) (d q : ℝ) (x : ℕ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (gap : d ≤ (x : ℝ)+b*q-Real.sqrt b) : 3/4 ≤ binMean b q (hit d x) := by
  have bp : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have point (k : ℕ) (_hk : k ≤ b) :
      1 + (-1/(b:ℝ))*((k : ℝ)-b*q)^2 ≤ hit d x k := by
    by_cases yes : d ≤ ((x+k : ℕ) : ℝ)
    · rw [hit,if_pos yes]
      have := mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1:ℝ) ≤ 0) bp.le) (sq_nonneg ((k:ℝ)-b*q))
      linarith
    · rw [hit,if_neg yes]
      push_cast at yes
      have dist : Real.sqrt b ≤ (b:ℝ)*q-k := by linarith
      have high := mul_self_le_mul_self (Real.sqrt_nonneg (b:ℝ)) dist
      have root := Real.sq_sqrt bp.le
      have sq : (b:ℝ) ≤ ((k:ℝ)-b*q)^2 := by nlinarith
      field_simp [bp.ne']
      nlinarith
  have inequ := mean_mono hq hq' point
  rw [mean_add,mean_const,mean_scale] at inequ
  have var : binMean b q (fun k => ((k:ℝ)-b*q)^2) = b*q*(1-q) := by
    simpa [sub_eq_add_neg] using quadratic b q 1 (-(b:ℝ)*q)
  rw [var] at inequ
  apply le_trans _ inequ
  field_simp [bp.ne']
  nlinarith [mul_nonneg bp.le (sq_nonneg (q-1/2))]

noncomputable def deviation (b : ℕ) (d : ℝ) (x : ℕ) : ℝ :=
  2*((x:ℝ)+(b:ℝ)/2-d)/Real.sqrt b

theorem log_tail {b : ℕ} (hb : 0 < b) (d : ℝ) (x : ℕ)
    (lo : 0 ≤ d-(x:ℝ)+Real.sqrt b) (hi : d-(x:ℝ)+Real.sqrt b ≤ b) :
    -Real.log 4 - (2-deviation b d x)^2 ≤ Real.log (tailProb b d x) := by
  have bp : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have root := Real.sqrt_pos.mpr bp
  have rsq := Real.sq_sqrt bp.le
  let q := (d-(x:ℝ)+Real.sqrt b)/(b:ℝ)
  have hq : 0 ≤ q := div_nonneg lo bp.le
  have hq' : q ≤ 1 := (div_le_one bp).mpr hi
  have bq : (b:ℝ)*q = d-(x:ℝ)+Real.sqrt b := by dsimp only [q]; field_simp
  have gap : d ≤ (x:ℝ)+(b:ℝ)*q-Real.sqrt b := by rw [bq]; linarith
  have hh := tilted_hit hb d q x hq hq' gap
  have change := tail_change b d q x
  have head : 1/4 ≤ (binMean b q (hit d x))^2 := by nlinarith [sq_nonneg (binMean b q (hit d x)-3/4)]
  have nonneg : 0 ≤ tailProb b d x := by unfold tailProb; positivity
  have edge : (1+4*(q-1/2)^2)^b ≤ Real.exp ((b:ℝ)*(4*(q-1/2)^2)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (4*(q-1/2)^2)]) b
  have exponent : (b:ℝ)*(4*(q-1/2)^2) = (2-deviation b d x)^2 := by
    have factor : 2-deviation b d x = 2*Real.sqrt b*(q-1/2) := by
      unfold deviation q
      field_simp [bp.ne',root.ne']
      ring_nf
      simp only [rsq]
      linear_combination -2 * Real.sqrt (b:ℝ) * rsq
    rw [factor]
    nlinarith only [show (Real.sqrt (b:ℝ))^2*(q-1/2)^2 = (b:ℝ)*(q-1/2)^2 by rw [rsq]]
  rw [exponent] at edge
  have out := (head.trans change).trans (mul_le_mul_of_nonneg_left edge nonneg)
  have ppos : 0 < tailProb b d x := by
    by_contra! h
    rw [le_antisymm h nonneg,zero_mul] at out
    norm_num at out
  have logs := Real.log_le_log (by norm_num : (0:ℝ)<1/4) out
  rw [Real.log_mul ppos.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_div (by norm_num) (by norm_num),Real.log_one] at logs
  linarith

end Green91CoarseTail
end

section
/- A weak Gaussian limit and half-line convergence for the exact fair binomial.
The characteristic function factorization is the finite binomial theorem. -/
namespace Green91FairLimit
open Finset MeasureTheory ProbabilityTheory Filter Complex
open scoped Topology
noncomputable section

def half : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
def z (n k : ℕ) : ℝ := (Real.sqrt n)⁻¹*(2*(k:ℝ)-n)
def law (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(binomial n half).map (z n),Measure.isProbabilityMeasure_map (Measurable.of_discrete.aemeasurable)⟩
def normal : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1,inferInstance⟩
def coin : Measure ℝ := bernoulliMeasure 1 (-1) half
local instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

private theorem coin_char (t : ℝ) :
    charFun coin t = (1/2 : ℂ)*cexp ((t : ℂ)*I) + (1/2 : ℂ)*cexp (-(t : ℂ)*I) := by
  rw [charFun_apply_real,coin,integral_bernoulliMeasure]
  norm_num [half,Complex.real_smul]

private theorem factor (n : ℕ) (t : ℝ) :
    charFun (law n : Measure ℝ) t = (charFun coin ((Real.sqrt n)⁻¹*t))^n := by
  rw [charFun_apply_real]
  change (∫ y : ℝ, cexp ((t:ℂ)*y*I) ∂((binomial n half).map (z n))) = _
  rw [integral_map (Measurable.of_discrete.aemeasurable) (by fun_prop),integral_binomial,
    coin_char,add_pow,Nat.range_succ_eq_Iic]
  apply sum_congr rfl
  intro k hk
  have le : k ≤ n := mem_Iic.mp hk
  let s : ℂ := ((Real.sqrt n)⁻¹*t : ℝ)
  have ex : cexp ((t:ℂ)*((z n k : ℝ):ℂ)*I) = (cexp (s*I))^k * (cexp (-s*I))^(n-k) := by
    rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add]
    apply congrArg Complex.exp
    dsimp [s,z]
    push_cast [Nat.cast_sub le]
    ring
  change _ = ((1/2:ℂ)*cexp (s*I))^k * ((1/2:ℂ)*cexp (-s*I))^(n-k) * _
  rw [ex,mul_pow,mul_pow,Complex.real_smul]
  norm_num [half]
  ring

theorem weak_limit : Tendsto law atTop (𝓝 normal) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  have zero : ∫ x : ℝ, id x ∂coin = 0 := by rw [coin,integral_bernoulliMeasure]; norm_num [half]
  have one : ∫ x : ℝ, (id ^ 2 : ℝ → ℝ) x ∂coin = 1 := by rw [coin,integral_bernoulliMeasure]; norm_num [half]
  have h := tendsto_charFun_inv_sqrt_mul_pow (X:=id) (P:=coin) aemeasurable_id zero one t
  simp only [Measure.map_id] at h
  simp_rw [factor]
  change Tendsto _ _ (𝓝 (charFun (gaussianReal 0 1) t))
  rw [charFun_gaussianReal]
  simpa [neg_div] using h

theorem halfline (y : ℝ) :
    Tendsto (fun n => (law n : Measure ℝ).real (Set.Ici (-y))) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Ici (-y)))) := by
  have null : (normal : Measure ℝ) (frontier (Set.Ici (-y))) = 0 := by
    change (gaussianReal 0 1) _ = _
    letI := nullSingletonClass_gaussianReal (μ:=0) (v:=1) one_ne_zero
    simp
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' weak_limit null
  exact (ENNReal.tendsto_toReal (measure_ne_top (normal : Measure ℝ) _)).comp h

end
end Green91FairLimit
end

section
/- Compact-uniform lower comparison for monotone half-line probabilities and
the identity relating the counting tail to the standardized binomial law. -/
namespace Green91CompactTail
open Finset MeasureTheory ProbabilityTheory Filter Set Green91FairLimit Green91CoarseTail Green91BlockTails Green91BlockEntropy
open scoped Topology
noncomputable section

def Q (n : ℕ) (y : ℝ) := (law n : Measure ℝ).real (Ici (-y))
def Phi (y : ℝ) := (gaussianReal 0 1).real (Ici (-y))

theorem prob_tail {b : ℕ} (hb : 0 < b) (d : ℝ) (x : ℕ) :
    Q b (deviation b d x) = tailProb b d x := by
  have root := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hb : (0:ℝ)<b)
  let s : Set ℕ := (z b) ⁻¹' Ici (-(deviation b d x))
  have mem (k : ℕ) : k ∈ s ↔ d ≤ ((x+k : ℕ):ℝ) := by
    change -(deviation b d x) ≤ z b k ↔ _
    unfold deviation z
    push_cast
    rw [← neg_div,← div_eq_inv_mul,div_le_div_iff_of_pos_right root]
    constructor <;> intro h <;> linarith
  change ((binomial b half).map (z b)).real _ = _
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
  change (binomial b half).real s = _
  rw [← integral_indicator_one (μ:=binomial b half) (s:=s) (by exact MeasurableSet.of_discrete),integral_binomial,← Nat.range_succ_eq_Iic]
  unfold tailProb binTail
  rw [Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro k hk
  have hkb := Nat.le_of_lt_succ (mem_range.mp hk)
  by_cases h : d ≤ ((x+k : ℕ):ℝ)
  · rw [if_pos h,Set.indicator_of_mem ((mem k).mpr h)]
    simp only [Pi.one_apply,smul_eq_mul,mul_one]
    change (b.choose k : ℝ)*(1/2)^k*(1-1/2)^(b-k) = _
    have hl : (1-1/2 : ℝ) = 1/2 := by norm_num
    rw [hl,mul_assoc,← pow_add,Nat.add_sub_of_le hkb,div_pow,one_pow,mul_one_div]
  · rw [if_neg h,Set.indicator_of_notMem (fun a => h ((mem k).mp a))]
    simp

theorem compact_lower {L T : ℝ → ℝ} (hL : Continuous L) (hT : Continuous T)
    (hgap : ∀ y, T y < L y) (henv : ∀ y, L y ≤ Phi y) (K : Set ℝ) (hK : IsCompact K) :
    ∀ᶠ n : ℕ in atTop, ∀ y ∈ K, T y ≤ Q n y := by
  classical
  have left (y : ℝ) : ∃ w < y, T y < L w := by
    have e : ∀ᶠ w in 𝓝 y, T y < L w := hL.continuousAt.eventually_const_lt (hgap y)
    have both := (e.filter_mono (nhdsWithin_le_nhds : 𝓝[<] y ≤ 𝓝 y)).and self_mem_nhdsWithin
    obtain ⟨w,hw,lt⟩ := both.exists
    exact ⟨w,lt,hw⟩
  choose w hw hTlt using left
  let c (y : ℝ) := (T y + L (w y))/2
  have ca (y) : T y < c y := by dsimp [c]; linarith [hTlt y]
  have cb (y) : c y < L (w y) := by dsimp [c]; linarith [hTlt y]
  let U (y : ℝ) := {v : ℝ | w y < v ∧ T v < c y}
  have nh (y : ℝ) (_ : y ∈ K) : U y ∈ 𝓝 y :=
    ((isOpen_lt continuous_const continuous_id).inter (isOpen_lt hT continuous_const)).mem_nhds ⟨hw y,ca y⟩
  obtain ⟨t,_,cov⟩ := hK.elim_nhds_subcover U nh
  have eventual : ∀ᶠ n : ℕ in atTop, ∀ v ∈ t, c v < Q n (w v) := by
    apply (eventually_all_finset t).mpr
    intro v _
    exact (halfline (w v)).eventually_const_lt ((cb v).trans_le (henv (w v)))
  filter_upwards [eventual] with n hn
  intro y hy
  obtain ⟨v,hv⟩ := mem_iUnion.mp (cov hy)
  obtain ⟨hvt,hu⟩ := mem_iUnion.mp hv
  obtain ⟨wl,hi⟩ := hu
  exact hi.le.trans ((hn v hvt).le.trans (measureReal_mono (Ici_subset_Ici.mpr (neg_le_neg wl.le))))

end
end Green91CompactTail
end

section
/- Uniform fourth moments and a quantitative transfer from compact bounds to
an average of logarithms, all for the exact finite binomial average. -/
namespace Green91TailTransfer
open Finset Green91BinomialDegree Green91BinomialMoments
open scoped Classical

theorem affine_mean (n : ℕ) (q u v : ℝ) :
    binMean n q (fun k => u*(k:ℝ)+v) = u*n*q+v := by
  rw [mean_add,mean_scale,mean,mean_const]
  ring

theorem fourth_bound (n : ℕ) (q u v : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    binMean n q (fun k => (u*(k:ℝ)+v)^4) ≤
      8*(u*n*q+v)^4 + 8*u^4*(3*((n:ℝ)/4)^2+n/4) := by
  let M := u*n*q+v
  have two (x y : ℝ) : (x+y)^4 ≤ 8*(x^4+y^4) := by
    nlinarith [mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ 5*(x+y)^2+2*(x^2+y^2) by positivity)]
  have point (k : ℕ) (_hk : k ≤ n) : (u*(k:ℝ)+v)^4 ≤ 8*M^4 + (8*u^4)*((k:ℝ)-n*q)^4 := by
    have h := two (u*((k:ℝ)-n*q)) M
    have eq : u*((k:ℝ)-n*q)+M = u*(k:ℝ)+v := by dsimp [M]; ring
    rw [eq,mul_pow] at h
    linarith
  have avg := mean_mono hq hq' point
  rw [mean_add,mean_const,mean_scale,centered_fourth] at avg
  apply avg.trans
  apply add_le_add (le_refl _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have vn : 0 ≤ (n:ℝ)*q*(1-q) := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hq) (sub_nonneg.mpr hq')
  have vle : (n:ℝ)*q*(1-q) ≤ n/4 := by nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg (q-1/2))]
  have sq := mul_self_le_mul_self vn vle
  have correction := mul_nonneg vn (mul_nonneg hq (sub_nonneg.mpr hq'))
  nlinarith

theorem log_transfer (n : ℕ) (q u v a R ε : ℝ) (f : ℕ → ℝ)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1) (hR : 1 ≤ R) (he : 0 ≤ ε)
    (localBound : ∀ k ≤ n, |u*(k:ℝ)+v| ≤ R →
      -Real.log 2 + a*(u*(k:ℝ)+v) - (u*(k:ℝ)+v)^2/2 - ε ≤ f k)
    (coarse : ∀ k ≤ n, -Real.log 4 - (2-(u*(k:ℝ)+v))^2 ≤ f k) :
    -Real.log 2 + a*(u*n*q+v) - ((u*n*q+v)^2+u^2*n*q*(1-q))/2 - ε -
      (16/R^2)*binMean n q (fun k => (u*(k:ℝ)+v)^4) ≤ binMean n q f := by
  let Y (k : ℕ) := u*(k:ℝ)+v
  have rpos : 0 < R^2 := sq_pos_of_pos (by linarith)
  have poly (k : ℕ) (hk : k ≤ n) :
      (-Real.log 2 - ε) + a*Y k + (-1/2)*(Y k)^2 + (-(16/R^2))*(Y k)^4 ≤ f k := by
    dsimp only [Y]
    let y := u*(k:ℝ)+v
    change (-Real.log 2-ε)+a*y+(-1/2)*y^2+(-(16/R^2))*y^4 ≤ f k
    by_cases small : |y| ≤ R
    · have h := localBound k hk small
      change -Real.log 2+a*y-y^2/2-ε ≤ f k at h
      have := mul_nonneg (show 0 ≤ 16/R^2 by positivity) (show 0 ≤ y^4 by positivity)
      linarith
    · have absle : R ≤ |y| := le_of_lt (lt_of_not_ge small)
      have sq := mul_self_le_mul_self (show 0 ≤ R by linarith) absle
      have high : R^2 ≤ y^2 := by nlinarith [sq_abs y]
      have ybig : 1 ≤ y^2 := by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) hR]
      have absorb : 16*y^2 ≤ 16/R^2*y^4 := by
        calc
          _ ≤ 16*y^4/R^2 := (le_div_iff₀ rpos).mpr (by nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr high)])
          _ = _ := by ring
      have l2 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
      have l4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
      have ay : a*y ≤ (1+y^2)/2 := by
        have aa := mul_self_le_mul_self ha ha'
        nlinarith [sq_nonneg (a-y)]
      have h := coarse k hk
      change -Real.log 4-(2-y)^2 ≤ f k at h
      nlinarith [sq_nonneg (y+1),sq_nonneg (y-1)]
  have h := mean_mono hq hq' poly
  simp only [mean_add,mean_scale,mean_const] at h
  dsimp only [Y] at h
  rw [affine_mean,quadratic] at h
  linarith

end Green91TailTransfer
end

section
/- A uniform analytic lower bound for the average of an external log tail when
the internal degree is binomial. The error tends to zero with the outside size. -/
namespace Green91LogTailAverage
open Real Finset Filter Green91CompactTail Green91CoarseTail Green91BlockEntropy
open Green91BinomialDegree Green91TailTransfer
open scoped Topology
noncomputable section

def slope := Real.sqrt (2/Real.pi)
def lower (y : ℝ) := -Real.log 2 + slope*y-y^2/2

theorem on_compacts (R ε : ℝ) (he : 0 < ε) : ∀ᶠ b : ℕ in atTop, ∀ (d : ℝ) (x : ℕ),
    |deviation b d x| ≤ R → lower (deviation b d x)-ε ≤ Real.log (tailProb b d x) := by
  let L (y : ℝ) := Real.exp (lower y)
  let T (y : ℝ) := Real.exp (lower y-ε)
  have hc : Continuous lower := by unfold lower; fun_prop
  have cmp (y) : T y < L y := Real.exp_lt_exp.mpr (by linarith)
  have env (y) : L y ≤ Phi y := by
    have eq : L y = (1/2:ℝ)*Real.exp (slope*y-y^2/2) := by
      unfold L lower
      rw [show -Real.log 2 + slope*y-y^2/2 = -Real.log 2 + (slope*y-y^2/2) by ring,
        Real.exp_add,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2),one_div]
    rw [eq]
    exact Green91GaussianTail.gaussian_lower y
  have lim := compact_lower (L:=L) (T:=T) (Real.continuous_exp.comp hc)
    (Real.continuous_exp.comp (hc.sub continuous_const)) cmp env (Set.Icc (-R) R) isCompact_Icc
  filter_upwards [lim,eventually_ge_atTop 1] with b hb pos
  intro d x hx
  have low := hb (deviation b d x) (abs_le.mp hx)
  rw [prob_tail (by omega)] at low
  exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) low)).mpr low

def u (b : ℕ) := 2/Real.sqrt b
def v (b : ℕ) (d : ℝ) := 2*((b:ℝ)/2-d)/Real.sqrt b
def center (n b : ℕ) (q d : ℝ) := u b*n*q+v b d

theorem dev_affine (b : ℕ) (d : ℝ) (k : ℕ) : deviation b d k = u b*(k:ℝ)+v b d := by
  unfold deviation u v
  ring

theorem fourth_uniform {n b : ℕ} (hb : 0 < b) (nb : n ≤ b) (q d : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (mu : |center n b q d| ≤ 1) :
    binMean n q (fun k => (u b*(k:ℝ)+v b d)^4) ≤ 64 := by
  have bound := fourth_bound n q (u b) (v b d) hq hq'
  have mp : (center n b q d)^4 ≤ 1 := by
    calc
      _ = |center n b q d|^4 := (Even.pow_abs (by decide : Even 4) _).symm
      _ ≤ (1:ℝ)^4 := pow_le_pow_left₀ (abs_nonneg _) mu 4
      _ = _ := by norm_num
  have bp : (0:ℝ)<b := Nat.cast_pos.mpr hb
  have large : (1:ℝ) ≤ b := by exact_mod_cast hb
  have size : (n:ℝ) ≤ b := Nat.cast_le.mpr nb
  have sq := mul_self_le_mul_self (Nat.cast_nonneg n) size
  have small : 3*((n:ℝ)/4)^2+n/4 ≤ (7/16:ℝ)*(b:ℝ)^2 := by
    nlinarith [mul_nonneg bp.le (sub_nonneg.mpr large)]
  have scale : (u b)^4 = 16/(b:ℝ)^2 := by
    unfold u
    rw [div_pow,show (Real.sqrt (b:ℝ))^4 = ((Real.sqrt (b:ℝ))^2)^2 by ring,Real.sq_sqrt bp.le]
    norm_num
  have right := mul_le_mul_of_nonneg_left small (show 0≤8*(u b)^4 by positivity)
  have cancel : 8*(u b)^4*((7/16:ℝ)*(b:ℝ)^2) = 56 := by rw [scale]; field_simp; norm_num
  rw [cancel] at right
  change _ ≤ 8*(center n b q d)^4+_ at bound
  linarith

theorem uniform_average (ε : ℝ) (he : 0 < ε) : ∀ᶠ b : ℕ in atTop,
    ∀ (n : ℕ) (q d : ℝ), n ≤ b → 0 ≤ q → q ≤ 1 → |center n b q d| ≤ 1 →
    (∀ k ≤ n, 0 ≤ d-(k:ℝ)+Real.sqrt b ∧ d-(k:ℝ)+Real.sqrt b ≤ b) →
    -Real.log 2 + slope*(center n b q d) - ((center n b q d)^2+(u b)^2*n*q*(1-q))/2 - ε ≤
      binMean n q (fun k => Real.log (tailProb b d k)) := by
  let R := 1+2048/ε
  have hR : 1 ≤ R := by dsimp only [R]; linarith [div_pos (by norm_num : (0:ℝ)<2048) he]
  have covers : (16/R^2)*64 ≤ ε/2 := by
    have hry : R*ε=ε+2048 := by dsimp [R]; field_simp
    have positive : 0 < R^2 := sq_pos_of_pos (by linarith)
    rw [div_mul_eq_mul_div,div_le_iff₀ positive]
    nlinarith [mul_nonneg (sub_nonneg.mpr hR) (show 0 ≤ R*ε by positivity)]
  have ste := on_compacts R (ε/2) (by linarith)
  filter_upwards [ste,eventually_ge_atTop 1] with b loc hb
  intro n q d size hq hq' mu thresholds
  have ha : 0 ≤ slope := Real.sqrt_nonneg _
  have ha' : slope ≤ 1 := by
    unfold slope
    rw [Real.sqrt_le_one]
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_three]
  have tr := log_transfer n q (u b) (v b d) slope R (ε/2) (fun k => Real.log (tailProb b d k))
    hq hq' ha ha' hR (by positivity)
    (fun k _ hk => by simpa only [lower,dev_affine] using loc d k (by rwa [dev_affine]))
    (fun k hk => by simpa only [dev_affine] using log_tail (by omega : 0<b) d k (thresholds k hk).1 (thresholds k hk).2)
  have fourth := fourth_uniform (by omega) size q d hq hq' mu
  have err := (mul_le_mul_of_nonneg_left fourth (show 0 ≤ 16/R^2 by positivity)).trans covers
  change _ ≤ binMean n q _ at tr
  unfold center
  linarith

end
end Green91LogTailAverage
end

section
/- Explicit bounds on the block parameters at a small square-root margin. -/
namespace Green91GrowthParameters
open Green91EdgeTilt

theorem kl_upper {e : ℝ} (he : 0 ≤ e) (hsmall : e ≤ 1/1000000) :
    binaryKL (1/2+e) (1/2) ≤ (2001/1000)*e^2 := by
  let a := 1+2*e
  let b := 1-2*e
  have ap : 0<a := by dsimp [a]; linarith
  have bp : 0<b := by dsimp [b]; linarith
  have sums := Real.log_le_sub_one_of_pos (mul_pos ap bp)
  rw [Real.log_mul ap.ne' bp.ne'] at sums
  have slo : Real.log a + Real.log b ≤ -4*e^2 := by dsimp [a,b] at sums ⊢; nlinarith
  have dif := Real.log_le_sub_one_of_pos (div_pos ap bp)
  rw [Real.log_div ap.ne' bp.ne'] at dif
  have ratio : a/b - 1 ≤ (4001/1000)*e := by
    rw [sub_le_iff_le_add,div_le_iff₀ bp]
    dsimp [a,b]
    nlinarith [mul_nonneg he (sub_nonneg.mpr hsmall)]
  have ldiff := mul_le_mul_of_nonneg_left (dif.trans ratio) he
  have plus : (1/2+e)/(1/2:ℝ) = a := by dsimp [a]; ring
  have minus : (1-(1/2+e))/(1-(1/2:ℝ)) = b := by dsimp [b]; ring
  rw [binaryKL,plus,minus]
  nlinarith

noncomputable def tilt (t : ℝ) := 1/2+3/(4*t)
noncomputable def threshold (N t : ℝ) := N/2+t/2000
noncomputable def mu (N R B t s : ℝ) := (2/s)*(R-1)*tilt t + 2*(B/2-threshold N t)/s

theorem geometry {N R B t s : ℝ} (big : 1000000000000 ≤ N) (rlo : N/16 ≤ R) (rhi : R-1 ≤ N/16)
    (bdef : B=N-R) (ht : 0 < t) (ts : t^2=N) (hs : 0 < s) (ss : s^2=B) :
    0 < tilt t ∧ tilt t < 1 ∧ threshold N t ≤ B ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ R-1 → 0 ≤ threshold N t-x+s ∧ threshold N t-x+s ≤ B) ∧
    95/1000 ≤ mu N R B t s ∧ mu N R B t s ≤ 96/1000 ∧
    (2/s)^2*(R-1)*tilt t*(1-tilt t) ≤ 667/10000 ∧
    (R-1)/2*binaryKL (tilt t) (1/2) ≤ 352/10000 := by
  have tlo : 1000000 ≤ t := by nlinarith
  have smallt : t ≤ N/1000000 := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr tlo)]
  have rpos : 0 ≤ R-1 := by linarith
  have zlo : (967/1000)*t ≤ s := (sq_le_sq₀ (by positivity) hs.le).mp (by nlinarith)
  have zhi : s ≤ (97/100)*t := (sq_le_sq₀ hs.le (by positivity)).mp (by nlinarith)
  let e := 3/(4*t)
  have ep : 0 < e := by dsimp [e]; positivity
  have esm : e ≤ 1/1000000 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have qt : tilt t*t = t/2+3/4 := by unfold tilt; field_simp
  have qp : 0 < tilt t := by change 0<1/2+e; linarith
  have qu : tilt t < 1 := by change 1/2+e<1; linarith
  have mst : mu N R B t s * (s*t) = (3/2)*(R-1)-t-N/1000 := by
    calc
      _ = 2*(R-1)*(tilt t*t)+(B-2*threshold N t)*t := by unfold mu; field_simp
      _ = _ := by rw [qt,bdef]; unfold threshold; nlinarith
  have stlo := mul_le_mul_of_nonneg_right zlo ht.le
  have sthi := mul_le_mul_of_nonneg_right zhi ht.le
  have lowerM : 95/1000 ≤ mu N R B t s := by
    apply le_of_mul_le_mul_right (a:=s*t) _ (mul_pos hs ht)
    rw [mst]
    nlinarith
  have upperM : mu N R B t s ≤ 96/1000 := by
    apply le_of_mul_le_mul_right (a:=s*t) _ (mul_pos hs ht)
    rw [mst]
    nlinarith
  refine ⟨qp,qu,by unfold threshold; linarith,?_,lowerM,upperM,?_,?_⟩
  · intro x x0 xr
    unfold threshold
    constructor <;> linarith
  · have pq : tilt t*(1-tilt t) ≤ 1/4 := by nlinarith [sq_nonneg (tilt t-1/2)]
    have den : (2/s)^2 = 4/B := by rw [div_pow,ss]; norm_num
    rw [den]
    have Bp : 0<B := by nlinarith
    have cap : (4/B)*(R-1)*tilt t*(1-tilt t) ≤ (R-1)/B := by
      have hh := mul_le_mul_of_nonneg_left pq (mul_nonneg (by positivity : 0 ≤ 4/B) rpos)
      calc
        _ = (4/B*(R-1))*(tilt t*(1-tilt t)) := by ring
        _ ≤ (4/B*(R-1))*(1/4) := hh
        _ = _ := by ring
    exact cap.trans ((div_le_iff₀ Bp).mpr (by linarith))
  · have square : N*e^2 = 9/16 := by rw [← ts]; dsimp [e]; field_simp; ring
    have first := mul_le_mul_of_nonneg_left (kl_upper ep.le esm) (show 0 ≤ (R-1)/2 by positivity)
    have second := mul_le_mul_of_nonneg_right rhi (show 0 ≤ (2001/2000)*e^2 by positivity)
    change (R-1)/2*binaryKL (1/2+e) (1/2) ≤ _
    nlinarith only [first,second,square]

end Green91GrowthParameters
end

section
/- The first moment grows exponentially at an explicit positive square-root margin. -/
namespace Green91ExponentialFirst
open Finset Filter Real Green91CutMoments Green91CutEndpoints Green91CutGrowth
open Green91BinomialDegree Green91BlockEntropy Green91EdgeTilt Green91CoverEntropy
open Green91GrowthParameters Green91LogTailAverage
open scoped Topology
noncomputable section

def margin (m : ℕ) := Real.sqrt ((2*m : ℕ):ℝ)/2000

private theorem score_from_average {n r b : ℕ} (q d : ℝ)
    (kb : b = n-r)
    (lo : 95/1000 ≤ center (r-1) b q d) (hi : center (r-1) b q d ≤ 96/1000)
    (var : (u b)^2*(↑(r-1 : ℕ):ℝ)*q*(1-q) ≤ 667/10000)
    (cost : ((r:ℝ)-1)/2*binaryKL q (1/2) ≤ 352/10000)
    (av : -Real.log 2 + Green91LogTailAverage.slope*(center (r-1) b q d) -
      ((center (r-1) b q d)^2+(u b)^2*(↑(r-1 : ℕ):ℝ)*q*(1-q))/2 - 1/10000 ≤
      binMean (r-1) q (fun k => Real.log (tailProb b d k))) :
    (r:ℝ)*(-Real.log 2+1/1000) ≤ score n r d q := by
  have a : (79/100 : ℝ) ≤ Green91LogTailAverage.slope := by
    unfold Green91LogTailAverage.slope
    exact (Real.lt_sqrt_of_sq_lt ((lt_div_iff₀ Real.pi_pos).mpr (by nlinarith [Real.pi_lt_d2]))).le
  have mp : 0 ≤ center (r-1) b q d := by linarith
  have h1 := mul_le_mul a lo (by norm_num : (0:ℝ)≤95/1000) (Real.sqrt_nonneg (2/Real.pi))
  have h2 := mul_self_le_mul_self mp hi
  have h3 : -Real.log 2+1/1000 ≤
      binMean (r-1) q (fun k => Real.log (tailProb b d k))-((r:ℝ)-1)/2*binaryKL q (1/2) := by
    nlinarith only [h1,h2,cost,var,av]
  have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg r)
  rw [score,← kb,Nat.cast_choose_two ℝ r]
  linarith

private theorem coefficient_absorbs {m r : ℕ} (hm : 1000000000000 ≤ m)
    (bounds : 2*m ≤ 16*r ∧ 16*r ≤ 2*m+15) (s : ℝ)
    (hs : (r:ℝ)*(-Real.log 2+1/1000) ≤ s) :
    Real.exp ((m:ℝ)/1000) ≤ ((2*m).choose m : ℝ)*Real.exp (16*s) := by
  have bp : (0:ℝ) < (2*m).choose m := by exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega)
  have lower : (2:ℝ)^(2*m) ≤ ((2*m:ℕ)+1 : ℝ)*((2*m).choose m : ℝ) := by
    have eq : (2:ℕ)^(2*m) = 4^m := by rw [pow_mul]; norm_num
    exact_mod_cast ((eq.trans_le (Nat.four_pow_le_two_mul_add_one_mul_central_binom m)) :
      2^(2*m) ≤ (2*m+1)*(2*m).choose m)
  have ln := Real.log_le_log (by positivity) lower
  rw [Real.log_pow,Real.log_mul (by positivity) bp.ne'] at ln
  have big : (1000000000000:ℝ) ≤ m := by exact_mod_cast hm
  let w := (m:ℝ)/4000
  have ew := Real.add_one_le_exp w
  have ww : 0 ≤ w := by dsimp [w]; positivity
  have sq := mul_self_le_mul_self (show 0 ≤ w+1 by linarith) ew
  have sqBig := mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr big)
  have logs : Real.log ((2*m:ℕ)+1 : ℝ) ≤ (m:ℝ)/2000 := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    rw [show (m:ℝ)/2000=w+w by unfold w; ring,Real.exp_add]
    apply le_trans _ sq
    dsimp only [w]
    push_cast
    nlinarith
  have l2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have nr : 2*(m:ℝ) ≤ 16*r := by exact_mod_cast bounds.1
  have rn : 16*(r:ℝ) ≤ 2*m+15 := by exact_mod_cast bounds.2
  have loss := mul_le_mul_of_nonneg_left l2 (sub_nonneg.mpr nr)
  apply (Real.le_log_iff_exp_le (mul_pos bp (Real.exp_pos _))).mp
  rw [Real.log_mul bp.ne' (Real.exp_pos _).ne',Real.log_exp]
  push_cast at ln logs
  nlinarith only [ln,logs,loss,rn,hs,nr,big]

theorem eventual_growth :
    ∀ᶠ m : ℕ in atTop, Real.exp ((m:ℝ)/1000) ≤ expectedCuts m (margin m) := by
  obtain ⟨B0,large⟩ := eventually_atTop.mp (uniform_average (1/10000) (by norm_num))
  filter_upwards [eventually_ge_atTop (max 1000000000000 B0)] with m hm
  let n := 2*m
  let r := (n+15)/16
  let b := n-r
  let k := r-1
  let t := Real.sqrt (n:ℝ)
  let s := Real.sqrt (b:ℝ)
  let q := tilt t
  let d := threshold n t
  have big : 1000000000000 ≤ m := (le_max_left _ _).trans hm
  have base : B0 ≤ m := (le_max_right _ _).trans hm
  have rn : r ≤ n := by dsimp [r,n]; omega
  have rr : 0 < r := by dsimp [r,n]; omega
  have bn : 0 < b := by dsimp [b,r,n]; omega
  have kg : k ≤ b := by dsimp [k,b,r,n]; omega
  have sb : B0 ≤ b := by dsimp [b,r,n]; omega
  have pc : 1 ≤ n := by dsimp [n]; omega
  have round₁ : n ≤ 16*r := by dsimp [r]; omega
  have round₂ : 16*r ≤ n+15 := by dsimp [r]; omega
  have castK : (k : ℝ) = (r:ℝ)-1 := by simpa only [k,Nat.cast_one] using (Nat.cast_sub (R:=ℝ) (show 1 ≤ r from rr))
  have gn : (1000000000000:ℝ) ≤ n := by exact_mod_cast (show 1000000000000 ≤ n by dsimp [n]; omega)
  have gr : (n:ℝ)/16 ≤ r := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<16)]
    exact_mod_cast (show n ≤ r*16 by omega)
  have gr' : (r:ℝ)-1 ≤ (n:ℝ)/16 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<16),← castK]
    exact_mod_cast (show k*16 ≤ n by dsimp [k,r]; omega)
  have gb : (b:ℝ) = (n:ℝ)-r := Nat.cast_sub rn
  have gt := Real.sqrt_pos.mpr (show (0:ℝ)<n by exact_mod_cast pc)
  have gs := Real.sqrt_pos.mpr (Nat.cast_pos.mpr bn)
  obtain ⟨qp,qu,db,region,lm,um,variance,cost⟩ := geometry gn gr gr' gb gt
    (Real.sq_sqrt (Nat.cast_nonneg n)) gs (Real.sq_sqrt (Nat.cast_nonneg b))
  have cent : center k b q d = mu n r b t s := by unfold center u v mu q d s; rw [castK]
  have A : 95/1000 ≤ center k b q d := cent.symm ▸ lm
  have B : center k b q d ≤ 96/1000 := cent.symm ▸ um
  have ab : |center k b q d| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have var : (u b)^2*(k:ℝ)*q*(1-q) ≤ 667/10000 := by rw [castK]; exact variance
  have actual := large b sb k q d kg qp.le qu.le ab (fun j hj => region j (Nat.cast_nonneg j)
    ((Nat.cast_le.mpr hj).trans_eq castK))
  have lower := score_from_average (n:=n) (r:=r) (b:=b) q d rfl A B var cost actual
  have de : d = margin m + (m:ℝ) := by dsimp only [d,threshold,margin,n,t]; push_cast; ring
  have accepted := sixteen_lower (m:=m) (by omega) (margin m) q qp qu (by rw [← de]; exact db)
  apply le_trans _ accepted
  rw [← de]
  exact coefficient_absorbs big ⟨round₁,round₂⟩ (score n r d q) lower

theorem exponential_first_moment :
    ∃ σ : ℝ, 1 < σ ∧ ∀ᶠ m : ℕ in atTop, σ^m ≤ expectedCuts m (margin m) := by
  refine ⟨Real.exp (1/1000),Real.one_lt_exp_iff.mpr (by norm_num),?_⟩
  filter_upwards [eventual_growth] with m hm
  rw [← Real.exp_nat_mul]
  convert hm using 2; ring

theorem margin_eq (m : ℕ) : margin m = (Real.sqrt 2/2000)*Real.sqrt m := by
  unfold margin
  push_cast
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  ring

theorem endpoints_at_margin :
    ∃ K : ℕ, 1 ≤ K ∧ Tendsto (fun m : ℕ =>
      endpointSum m (m/K) (margin m) / (single m (margin m) : ℝ) / expectedCuts m (margin m))
      atTop (nhds 0) := by
  obtain ⟨σ,hs,g⟩ := exponential_first_moment
  exact endpoints_negligible hs margin g

end
end Green91ExponentialFirst
end

section
/- Quantitative truncation of the exact overlap sum at the explicit margin.
The remainder after removing the central interval is exponentially small. -/
namespace Green91TruncatedOverlap
open Finset Filter Real Green91CutMoments Green91CutEndpoints Green91ExponentialFirst
open scoped Topology
noncomputable section

def radius (m : ℕ) := m / 100000

def middle (m : ℕ) (h : ℝ) : ℝ :=
  ∑ k ∈ Ioo (radius m) (m-radius m), term m h k

theorem split (m : ℕ) (h : ℝ) :
    overlapSum m h = middle m h + endpointSum m (radius m) h := by
  let r := radius m
  have rm : r ≤ m := Nat.div_le_self _ _
  have un : Ioo r (m-r) ∪ endpointSet m r = range (m+1) := by
    ext k
    simp only [endpointSet,mem_union,mem_range,mem_Ico,mem_Ioo]
    omega
  have dis : Disjoint (Ioo r (m-r)) (endpointSet m r) := by
    apply Finset.disjoint_left.mpr
    intro k hk he
    simp only [endpointSet,mem_union,mem_range,mem_Ico,mem_Ioo] at hk he
    omega
  change (∑ k ∈ range (m+1), term m h k) = _
  rw [← un,sum_union dis]
  rfl

theorem finite_endpoints (m : ℕ) (h : ℝ) :
    endpointSum m (radius m) h ≤ 2*(single m h : ℝ)*Real.exp ((m:ℝ)/2000) := by
  let r := radius m
  let x : ℝ := 1/16384
  have xp : 0 < x := by norm_num [x]
  have x1 : x ≤ 1 := by norm_num [x]
  have rm : r ≤ m := Nat.div_le_self _ _
  have cut : 100000*(r:ℝ) ≤ m := by
    exact_mod_cast (show 100000*r ≤ m from Nat.mul_div_le m 100000)
  have lx : -Real.log x ≤ 14 := by
    dsimp [x]
    rw [one_div,Real.log_inv,neg_neg,show (16384:ℝ) = 2^14 by norm_num,Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num
    linarith
  have la := Real.log_le_sub_one_of_pos (show 0<1+x by linarith)
  have p := mul_le_mul_of_nonneg_left la (Nat.cast_nonneg m)
  have t := mul_le_mul_of_nonneg_left lx (Nat.cast_nonneg r)
  have scalar : ((1+x)^m / x^r)^2 ≤ Real.exp ((m:ℝ)/2000) := by
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_pow,Real.log_div (by positivity) (pow_pos xp r).ne',Real.log_pow,Real.log_pow]
    dsimp only [x] at p
    have mp := Nat.cast_nonneg (α:=ℝ) m
    push_cast
    nlinarith only [p,t,cut,mp]
  have h1 := small_overlap rm h xp x1
  have h2 := mul_le_mul_of_nonneg_left scalar (Nat.cast_nonneg (single m h))
  have h3 := endpoints_le_twice rm h
  change endpointSum m r h ≤ _
  linarith only [h1,h2,h3]

theorem normalized_endpoints :
    ∀ᶠ m : ℕ in atTop,
      endpointSum m (radius m) (margin m) / (single m (margin m) : ℝ) / expectedCuts m (margin m)
      ≤ 2*Real.exp (-(m:ℝ)/2000) := by
  filter_upwards [eventual_growth] with m he
  let F : ℝ := single m (margin m)
  have ep : 0 < expectedCuts m (margin m) := (Real.exp_pos _).trans_le he
  have fp : 0 < F := by
    by_contra hn
    have eq := le_antisymm (le_of_not_gt hn) (Nat.cast_nonneg (single m (margin m)))
    unfold expectedCuts at ep
    change 0 < ↑((2*m).choose m)*F/(2:ℝ)^((2*m).choose 2) at ep
    simp [eq] at ep
  have h := finite_endpoints m (margin m)
  change endpointSum m (radius m) (margin m) / F / expectedCuts m (margin m) ≤ _
  calc
    _ ≤ (2*Real.exp ((m:ℝ)/2000))/expectedCuts m (margin m) := by
      apply div_le_div_of_nonneg_right _ ep.le
      apply (div_le_iff₀ fp).mpr
      linarith only [h]
    _ ≤ (2*Real.exp ((m:ℝ)/2000))/Real.exp ((m:ℝ)/1000) :=
      div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) he
    _ = _ := by rw [mul_div_assoc,← Real.exp_sub]; congr 2; ring

theorem central_suffices {C : ℝ}
    (central : ∀ᶠ m : ℕ in atTop, middle m (margin m) ≤
      C*(single m (margin m) : ℝ)*expectedCuts m (margin m)) :
    ∀ᶠ m : ℕ in atTop, (2:ℝ)^((2*m).choose 2)*overlapSum m (margin m) <
      (C+3)*((2*m).choose m : ℝ)*(single m (margin m) : ℝ)^2 := by
  filter_upwards [eventual_growth,central] with m he hc
  let F : ℝ := single m (margin m)
  let E := expectedCuts m (margin m)
  let D : ℝ := 2^((2*m).choose 2)
  let B : ℝ := (2*m).choose m
  have fp : 0 ≤ F := Nat.cast_nonneg _
  have ep : 0 < E := (Real.exp_pos _).trans_le he
  have dp : 0 < D := by dsimp [D]; positivity
  have fe : E*D = B*F := by dsimp [E,expectedCuts,D,B,F]; field_simp
  have pos : 0 < F := by
    by_contra hn
    have eq := le_antisymm (le_of_not_gt hn) fp
    rw [eq,mul_zero] at fe
    exact (mul_pos ep dp).ne' fe
  have small := finite_endpoints m (margin m)
  have gain : Real.exp ((m:ℝ)/2000) ≤ E :=
    (Real.exp_le_exp.mpr (by have := Nat.cast_nonneg (α:=ℝ) m; linarith)).trans he
  have two := mul_le_mul_of_nonneg_left gain (show 0 ≤ 2*F by positivity)
  have all : overlapSum m (margin m) < (C+3)*F*E := by
    rw [split]
    change middle m (margin m) ≤ C*F*E at hc
    change endpointSum m (radius m) (margin m) ≤ 2*F*_ at small
    nlinarith only [small,two,hc,mul_pos pos ep]
  change D*overlapSum m (margin m) < (C+3)*B*F^2
  calc
    _ < D*((C+3)*F*E) := mul_lt_mul_of_pos_left all dp
    _ = (C+3)*F*(E*D) := by ring
    _ = _ := by rw [fe]; ring

end
end Green91TruncatedOverlap
end

section
/- Transport the two endpoint estimates to arbitrary balanced-cut representatives. -/
namespace Green91PendingInteriorProof
open Green91 Finset Real Filter Green91Overlap Green91CutMoments Green91CutProbability
open Green91CutEndpoints Green91ExponentialFirst Green91TruncatedOverlap
open scoped Classical Topology

set_option maxHeartbeats 1500000 in
theorem endpoints : OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1_H2_R1.H1
  filter_upwards [eventual_growth] with m he
  intro s t hs ht
  dsimp only
  rw [← margin_eq]
  let h := margin m
  let r := radius m
  let F : ℝ := single m h
  let B : ℝ := (2*m).choose m
  let D : ℝ := 2^((2*m).choose 2)
  let E := expectedCuts m h
  let good := fun (G : Graph m) (u : Finset (V m)) => ∀ v, h ≤ (friendliness G u v : ℝ)
  let rawF := (univ.filter fun G : Graph m => good G s).card
  let rawJ := fun k : ℕ => (univ.filter fun G : Graph m => good G (t k) ∧ good G s).card
  have sm : s ∈ cuts m := mem_powersetCard.mpr ⟨subset_univ _,hs⟩
  have j (k : ℕ) (hk : k ≤ m) : joint h (t k) s = pair m h k := by
    have ts : t k ∈ cuts m := mem_powersetCard.mpr ⟨subset_univ _,(ht k hk).1⟩
    rw [joint_eq_pair h sm ts,(ht k hk).2]
  have raw_j (k : ℕ) : rawJ k = joint h (t k) s := by
    unfold rawJ joint
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro G _
    rfl
  have f : (rawF : ℝ) = F := by
    have eq := joint_eq_pair h sm sm
    rw [inter_self,hs,pair_diagonal] at eq
    change _ = (single m h : ℝ)
    rw [← eq]
    apply Nat.cast_inj.mpr
    unfold rawF joint
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro G _
    exact and_self_iff.symm
  change D*(∑ k ∈ endpointSet m r, (m.choose k : ℝ)^2*(rawJ k : ℝ)) ≤
    2*B*(rawF : ℝ)^2
  rw [f]
  have rm : r ≤ m := Nat.div_le_self _ _
  have terms : (∑ k ∈ endpointSet m r, (m.choose k : ℝ)^2*(rawJ k : ℝ)) =
      endpointSum m r h := by
    unfold endpointSum
    apply sum_congr rfl
    intro k hk
    have ku : k ≤ m := by
      simp only [endpointSet,mem_union,mem_range,mem_Ico] at hk
      omega
    rw [raw_j,j k ku]
    rfl
  rw [terms]
  have gain : Real.exp ((m:ℝ)/2000) ≤ E :=
    (Real.exp_le_exp.mpr (by have := Nat.cast_nonneg (α:=ℝ) m; linarith)).trans he
  have fp : 0 ≤ F := Nat.cast_nonneg _
  have dp : 0 < D := by dsimp [D]; positivity
  have small : endpointSum m r h ≤ 2*F*E :=
    (finite_endpoints m h).trans (mul_le_mul_of_nonneg_left gain (by positivity))
  have fe : E*D = B*F := by dsimp [E,expectedCuts,D,B,F]; field_simp
  calc
    _ ≤ D*(2*F*E) := mul_le_mul_of_nonneg_left small dp.le
    _ = 2*F*(E*D) := by ring
    _ = _ := by rw [fe]; ring

end Green91PendingInteriorProof
end

theorem OMA.solution : OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1_H2_R1.H1 := Green91PendingInteriorProof.endpoints
