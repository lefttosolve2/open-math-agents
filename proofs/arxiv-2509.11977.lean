import OMAStatements.S_arxiv_2509_11977
import Mathlib.Tactic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finsupp.Order
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Relation

namespace OMA_2509_11977_Proof

open OMA.S_arxiv_2509_11977
open scoped BigOperators

section Section1

variable {n : ℕ}

def expSum (a : Exponent n) : ℕ := ∑ j : Fin n, a j

def subsetSum (a : Exponent n) (A : Finset (Fin n)) : ℕ := ∑ j ∈ A, a j

noncomputable def indVec (S : Support n) : Exponent n :=
  ∑ j ∈ S, Finsupp.single j 1

noncomputable def swapVec (a : Exponent n) (i j : Fin n) : Exponent n :=
  a - Finsupp.single i 1 + Finsupp.single j 1

lemma indVec_apply (S : Support n) (v : Fin n) :
    indVec S v = if v ∈ S then 1 else 0 := by
  classical
  simp only [indVec, Finsupp.finsetSum_apply, Finsupp.single_apply]
  by_cases hv : v ∈ S
  · rw [if_pos hv, Finset.sum_eq_single v]
    · simp
    · intro b _ hbv; simp [hbv]
    · intro h; exact (h hv).elim
  · rw [if_neg hv]
    apply Finset.sum_eq_zero
    intro b hb
    have hbv : b ≠ v := fun h => hv (h ▸ hb)
    simp [hbv]

lemma subsetSum_indVec (S A : Finset (Fin n)) :
    subsetSum (indVec S) A = (A ∩ S).card := by
  classical
  simp only [subsetSum, indVec_apply, Finset.sum_boole, Nat.cast_id]
  rfl

lemma expSum_indVec (S : Support n) : expSum (indVec S) = S.card := by
  have h := subsetSum_indVec S Finset.univ
  simpa [expSum, subsetSum] using h

lemma subsetSum_add (a b : Exponent n) (A : Finset (Fin n)) :
    subsetSum (a + b) A = subsetSum a A + subsetSum b A := by
  simp [subsetSum, Finset.sum_add_distrib]

lemma expSum_add (a b : Exponent n) : expSum (a + b) = expSum a + expSum b :=
  subsetSum_add a b Finset.univ

lemma subsetSum_union_add_inter (a : Exponent n) (A B : Finset (Fin n)) :
    subsetSum a (A ∪ B) + subsetSum a (A ∩ B) = subsetSum a A + subsetSum a B := by
  simpa [subsetSum] using Finset.sum_union_inter (f := fun j => a j) (s₁ := A) (s₂ := B)

lemma subsetSum_mono_set (a : Exponent n) {A B : Finset (Fin n)} (h : A ⊆ B) :
    subsetSum a A ≤ subsetSum a B :=
  Finset.sum_le_sum_of_subset h

lemma subsetSum_le_expSum (a : Exponent n) (A : Finset (Fin n)) :
    subsetSum a A ≤ expSum a :=
  subsetSum_mono_set a (Finset.subset_univ A)

lemma subsetSum_single (i : Fin n) (A : Finset (Fin n)) :
    subsetSum (Finsupp.single i 1) A = if i ∈ A then 1 else 0 := by
  classical
  have h : Finsupp.single i 1 = indVec {i} := by simp [indVec]
  rw [h, subsetSum_indVec]
  by_cases hi : i ∈ A <;> simp [hi]

lemma expSum_single (i : Fin n) : expSum (Finsupp.single i 1) = 1 := by
  have h := subsetSum_single i Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte] at h
  exact h

lemma swapVec_apply (a : Exponent n) (i j v : Fin n) :
    swapVec a i j v = (a v - if i = v then 1 else 0) + (if j = v then 1 else 0) := by
  simp [swapVec, Finsupp.single_apply]

lemma swapVec_add_single (a : Exponent n) (i j : Fin n) (hi : 0 < a i) :
    swapVec a i j + Finsupp.single i 1 = a + Finsupp.single j 1 := by
  ext v
  simp only [Finsupp.add_apply, swapVec_apply, Finsupp.single_apply]
  split_ifs with h1 h2
  · subst h1; omega
  · subst h1; omega
  · omega
  · omega

lemma expSum_swapVec (a : Exponent n) (i j : Fin n) (hi : 0 < a i) :
    expSum (swapVec a i j) = expSum a := by
  have h := congrArg expSum (swapVec_add_single a i j hi)
  simp only [expSum_add, expSum_single] at h
  omega

lemma subsetSum_swapVec_add (a : Exponent n) (i j : Fin n) (hi : 0 < a i) (A : Finset (Fin n)) :
    subsetSum (swapVec a i j) A + (if i ∈ A then 1 else 0) =
      subsetSum a A + (if j ∈ A then 1 else 0) := by
  have h := congrArg (fun x => subsetSum x A) (swapVec_add_single a i j hi)
  simp only [subsetSum_add, subsetSum_single] at h
  exact h

lemma eq_of_le_of_expSum_eq {a b : Exponent n} (hle : a ≤ b) (hsum : expSum a = expSum b) :
    a = b := by
  ext v
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin n)), a j ≤ b j := fun j _ => hle j
  have h2 := Finset.sum_eq_sum_iff_of_le h1
  exact (h2.mp hsum) v (Finset.mem_univ v)

lemma indVec_le_iff (a : Exponent n) (S : Support n) :
    indVec S ≤ a ↔ ∀ j ∈ S, 0 < a j := by
  constructor
  · intro h j hj
    have := h j
    rw [indVec_apply, if_pos hj] at this
    omega
  · intro h v
    rw [indVec_apply]
    split_ifs with hv
    · exact h v hv
    · exact Nat.zero_le _

lemma le_sub_indVec_iff {a u : Exponent n} {S : Support n} :
    ((∀ j ∈ S, 0 < a j) ∧ u ≤ a - indVec S) ↔ u + indVec S ≤ a := by
  constructor
  · rintro ⟨hpos, hle⟩ v
    have hv := hle v
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, indVec_apply] at hv ⊢
    split_ifs at hv ⊢ with h
    · have := hpos v h; omega
    · omega
  · intro hle
    refine ⟨?_, ?_⟩
    · intro j hj
      have := hle j
      simp only [Finsupp.add_apply, indVec_apply, if_pos hj] at this
      omega
    · intro v
      have := hle v
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, indVec_apply] at this ⊢
      omega

def posDiff (a b : Exponent n) : ℕ := ∑ j : Fin n, (a j - b j)

lemma posDiff_eq_zero_iff {a b : Exponent n} (hsum : expSum a = expSum b) :
    posDiff a b = 0 ↔ a = b := by
  constructor
  · intro h0
    have hle : a ≤ b := by
      intro v
      have hv : a v - b v = 0 :=
        (Finset.sum_eq_zero_iff.mp h0) v (Finset.mem_univ v)
      omega
    exact eq_of_le_of_expSum_eq hle hsum
  · rintro rfl
    simp [posDiff]

lemma posDiff_symm {a b : Exponent n} (hsum : expSum a = expSum b) :
    posDiff a b = posDiff b a := by
  have h1 : ∀ j : Fin n, a j + (b j - a j) = b j + (a j - b j) := fun j => by omega
  have h2 : ∑ j : Fin n, (a j + (b j - a j)) = ∑ j : Fin n, (b j + (a j - b j)) :=
    Finset.sum_congr rfl fun j _ => h1 j
  simp only [Finset.sum_add_distrib] at h2
  change expSum a + posDiff b a = expSum b + posDiff a b at h2
  omega

lemma posDiff_swapVec_left {a b : Exponent n} {i j : Fin n}
    (hi : b i < a i) (hj : a j < b j) :
    posDiff (swapVec a i j) b + 1 = posDiff a b := by
  have hne : i ≠ j := by intro h; subst h; omega
  have hterm : ∀ v : Fin n,
      (swapVec a i j v - b v) + (if v = i then 1 else 0) = a v - b v := by
    intro v
    rw [swapVec_apply]
    by_cases hvi : v = i
    · subst hvi
      have hji : j ≠ v := hne.symm
      simp [hji]; omega
    · by_cases hvj : v = j
      · subst hvj
        have hij : i ≠ v := hne
        simp [hij, hvi]; omega
      · have hij : i ≠ v := fun h => hvi h.symm
        have hji : j ≠ v := fun h => hvj h.symm
        simp [hij, hji, hvi]
  have hsum : ∑ v : Fin n, ((swapVec a i j v - b v) + (if v = i then 1 else 0)) =
      ∑ v : Fin n, (a v - b v) :=
    Finset.sum_congr rfl fun v _ => hterm v
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  exact hsum

lemma posDiff_swapVec_right {a b : Exponent n} {i j : Fin n}
    (hi : b i < a i) (hj : a j < b j) :
    posDiff a (swapVec b j i) + 1 = posDiff a b := by
  have hne : i ≠ j := by intro h; subst h; omega
  have hterm : ∀ v : Fin n,
      (a v - swapVec b j i v) + (if v = i then 1 else 0) = a v - b v := by
    intro v
    rw [swapVec_apply]
    by_cases hvi : v = i
    · subst hvi
      have hji : j ≠ v := hne.symm
      simp [hji]; omega
    · by_cases hvj : v = j
      · subst hvj
        have hij : i ≠ v := hne
        simp [hij, hvi]; omega
      · have hij : i ≠ v := fun h => hvi h.symm
        have hji : j ≠ v := fun h => hvj h.symm
        simp [hij, hji, hvi]
  have hsum : ∑ v : Fin n, ((a v - swapVec b j i v) + (if v = i then 1 else 0)) =
      ∑ v : Fin n, (a v - b v) :=
    Finset.sum_congr rfl fun v _ => hterm v
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  exact hsum

noncomputable def addFinset (A B : Finset (Exponent n)) : Finset (Exponent n) :=
  by classical exact (A ×ˢ B).image (fun p => p.1 + p.2)

lemma mem_addFinset {A B : Finset (Exponent n)} {x : Exponent n} :
    x ∈ addFinset A B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = x := by
  classical
  simp only [addFinset, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, h⟩; exact ⟨a, ha, b, hb, h⟩
  · rintro ⟨a, ha, b, hb, h⟩; exact ⟨a, b, ⟨ha, hb⟩, h⟩

noncomputable def powFinset (U : Finset (Exponent n)) : ℕ → Finset (Exponent n)
  | 0 => {0}
  | k + 1 => addFinset (powFinset U k) U

lemma monomial_mem_generatedIdeal_iff {K : Type} [Field K]
    (U : Finset (Exponent n)) (b : Exponent n) :
    MvPolynomial.monomial b (1 : K) ∈ generatedIdeal K U ↔ ∃ a ∈ U, a ≤ b := by
  constructor
  · intro hmem
    rw [generatedIdeal, Submodule.mem_span_set] at hmem
    rcases hmem with ⟨c, hc_supp, hc_eq⟩
    have hcoeff : MvPolynomial.coeff b (MvPolynomial.monomial b (1 : K)) = (1 : K) := by
      simp [MvPolynomial.coeff_monomial]
    rw [← hc_eq, Finsupp.sum, MvPolynomial.coeff_sum] at hcoeff
    have hex : ∃ f ∈ c.support, MvPolynomial.coeff b (c f • f) ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ f ∈ c.support, MvPolynomial.coeff b (c f • f) = 0 :=
        Finset.sum_eq_zero hall
      exact one_ne_zero (hcoeff.symm.trans h0)
    rcases hex with ⟨f, hf_supp, hf_ne⟩
    have hf_mem := hc_supp hf_supp
    rcases hf_mem with ⟨a, haU, rfl⟩
    refine ⟨a, haU, ?_⟩
    rw [smul_eq_mul, MvPolynomial.coeff_mul] at hf_ne
    have hexp : ∃ p ∈ Finset.antidiagonal b,
        MvPolynomial.coeff p.1 (c (MvPolynomial.monomial a (1 : K))) *
          MvPolynomial.coeff p.2 (MvPolynomial.monomial a (1 : K)) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hf_ne (Finset.sum_eq_zero hall)
    rcases hexp with ⟨⟨p1, p2⟩, hp, hne⟩
    rw [Finset.mem_antidiagonal] at hp
    rw [MvPolynomial.coeff_monomial] at hne
    have ha_eq : a = p2 := by
      by_contra hne_a
      simp [hne_a] at hne
    subst ha_eq
    intro v
    have hv := congrArg (fun x => x v) hp
    simp only [Finsupp.add_apply] at hv
    omega
  · rintro ⟨a, haU, hle⟩
    have hba : (b - a) + a = b := by
      ext v
      have := hle v
      simp only [Finsupp.add_apply, Finsupp.tsub_apply]
      omega
    have hmul : MvPolynomial.monomial (b - a) (1 : K) * MvPolynomial.monomial a (1 : K) =
        MvPolynomial.monomial b (1 : K) := by
      rw [MvPolynomial.monomial_mul, one_mul, hba]
    rw [← hmul]
    apply Ideal.mul_mem_left
    exact Ideal.subset_span ⟨a, haU, rfl⟩

lemma generatedIdeal_mul {K : Type} [Field K]
    (A B : Finset (Exponent n)) :
    generatedIdeal K A * generatedIdeal K B = generatedIdeal K (addFinset A B) := by
  simp only [generatedIdeal, Ideal.span_mul_span]
  congr 1
  ext f
  simp only [Set.mem_mul, Set.mem_ofPred, mem_addFinset]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by rw [MvPolynomial.monomial_mul, mul_one]⟩
  · rintro ⟨x, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨MvPolynomial.monomial a 1, ⟨a, ha, rfl⟩,
           MvPolynomial.monomial b 1, ⟨b, hb, rfl⟩,
           by rw [MvPolynomial.monomial_mul, mul_one]⟩

lemma generatedIdeal_pow {K : Type} [Field K]
    (U : Finset (Exponent n)) (k : ℕ) :
    (generatedIdeal K U) ^ k = generatedIdeal K (powFinset U k) := by
  induction k with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    simp only [generatedIdeal, powFinset, Finset.mem_singleton, exists_eq_left]
    have hset : {f : MvPolynomial (Fin n) K | f = MvPolynomial.monomial 0 (1 : K)} = {1} := by
      ext f
      simp [MvPolynomial.monomial_zero']
    rw [hset, Ideal.span_singleton_one]
  | succ k ih =>
    rw [pow_succ, ih, powFinset, generatedIdeal_mul]

lemma KoszulFace_generatedIdeal_iff {K : Type} [Field K]
    (U : Finset (Exponent n)) (a : Exponent n) (S : Support n) :
    KoszulFace (generatedIdeal K U) a S ↔ ∃ u ∈ U, u + indVec S ≤ a := by
  simp only [KoszulFace, indVec, monomial_mem_generatedIdeal_iff]
  constructor
  · rintro ⟨hpos, u, huU, hle⟩
    exact ⟨u, huU, le_sub_indVec_iff.mp ⟨hpos, hle⟩⟩
  · rintro ⟨u, huU, hle⟩
    obtain ⟨hpos, hsub⟩ := le_sub_indVec_iff.mpr hle
    exact ⟨hpos, u, huU, hsub⟩

end Section1

section Section2

variable {n : ℕ}

structure IsRankFn (ρ : Finset (Fin n) → ℕ) : Prop where
  zero : ρ ∅ = 0
  mono : ∀ {A B : Finset (Fin n)}, A ⊆ B → ρ A ≤ ρ B
  submod : ∀ A B : Finset (Fin n), ρ (A ∪ B) + ρ (A ∩ B) ≤ ρ A + ρ B

lemma isRankFn_zero : IsRankFn (fun _ : Finset (Fin n) => 0) where
  zero := rfl
  mono := fun _ => le_rfl
  submod := fun _ _ => le_rfl

lemma isRankFn_add {ρ₁ ρ₂ : Finset (Fin n) → ℕ} (h1 : IsRankFn ρ₁) (h2 : IsRankFn ρ₂) :
    IsRankFn (fun A => ρ₁ A + ρ₂ A) where
  zero := by simp [h1.zero, h2.zero]
  mono := fun h => Nat.add_le_add (h1.mono h) (h2.mono h)
  submod := fun A B => by
    have s1 := h1.submod A B
    have s2 := h2.submod A B
    omega

lemma isRankFn_smul {ρ : Finset (Fin n) → ℕ} (hρ : IsRankFn ρ) (k : ℕ) :
    IsRankFn (fun A => k * ρ A) where
  zero := by simp [hρ.zero]
  mono := fun h => Nat.mul_le_mul_left k (hρ.mono h)
  submod := fun A B => by
    have s := hρ.submod A B
    have hmul := Nat.mul_le_mul_left k s
    linarith

def BaseSet (ρ : Finset (Fin n) → ℕ) : Set (Exponent n) :=
  { a | expSum a = ρ Finset.univ ∧ ∀ A : Finset (Fin n), subsetSum a A ≤ ρ A }

lemma baseSet_finite (ρ : Finset (Fin n) → ℕ) : (BaseSet ρ).Finite := by
  let M := ρ Finset.univ
  have hsub : BaseSet ρ ⊆ { a : Exponent n | ∀ j : Fin n, a j ≤ M } := by
    intro a ha j
    have hle : a j ≤ expSum a :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have ha1 : expSum a = M := ha.1
    omega
  refine Set.Finite.subset ?_ hsub
  let f : ({ a : Exponent n | ∀ j : Fin n, a j ≤ M } : Set (Exponent n)) → (Fin n → Fin (M + 1)) :=
    fun a j => ⟨a.1 j, Nat.lt_succ_of_le (a.2 j)⟩
  have : Finite ({ a : Exponent n | ∀ j : Fin n, a j ≤ M } : Set (Exponent n)) := by
    refine Finite.of_injective f ?_
    intro x y hxy
    ext j
    exact congrArg Fin.val (congrFun hxy j)
  exact Set.toFinite _

noncomputable def baseFinset (ρ : Finset (Fin n) → ℕ) : Finset (Exponent n) :=
  (baseSet_finite ρ).toFinset

lemma mem_baseFinset {ρ : Finset (Fin n) → ℕ} {a : Exponent n} :
    a ∈ baseFinset ρ ↔ a ∈ BaseSet ρ :=
  Set.Finite.mem_toFinset (baseSet_finite ρ)

lemma baseSet_nonempty {ρ : Finset (Fin n) → ℕ} (hρ : IsRankFn ρ) :
    (BaseSet ρ).Nonempty := by
  let initSet : ℕ → Finset (Fin n) := fun m => Finset.univ.filter (fun j : Fin n => j.val < m)
  have hinit0 : initSet 0 = ∅ := by ext j; simp [initSet]
  have hinitn : initSet n = Finset.univ := by ext j; simp [initSet]
  have hinit_succ : ∀ m (hm : m < n),
      initSet (m + 1) = insert ⟨m, hm⟩ (initSet m) := by
    intro m hm
    ext j
    simp only [initSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]
    omega
  have hnotmem : ∀ m (hm : m < n), (⟨m, hm⟩ : Fin n) ∉ initSet m := by
    intro m hm; simp [initSet]
  let a : Exponent n :=
    Finsupp.equivFunOnFinite.symm (fun j : Fin n => ρ (initSet (j.val + 1)) - ρ (initSet j.val))
  have ha_app : ∀ j : Fin n, a j = ρ (initSet (j.val + 1)) - ρ (initSet j.val) :=
    fun j => rfl
  have hmono_step : ∀ m (hm : m < n), ρ (initSet m) ≤ ρ (initSet (m + 1)) := by
    intro m hm
    apply hρ.mono
    rw [hinit_succ m hm]
    exact Finset.subset_insert _ _
  have hsum_init : ∀ m ≤ n, subsetSum a (initSet m) = ρ (initSet m) := by
    intro m
    induction m with
    | zero => intro _; simp [subsetSum, hinit0, hρ.zero]
    | succ m ih =>
      intro hm
      have hlt : m < n := Nat.lt_of_succ_le hm
      conv_lhs => rw [hinit_succ m hlt]
      rw [subsetSum, Finset.sum_insert (hnotmem m hlt)]
      change a ⟨m, hlt⟩ + subsetSum a (initSet m) = ρ (initSet (m + 1))
      rw [ih (Nat.le_of_lt hlt), ha_app]
      dsimp only
      have := hmono_step m hlt
      omega
  have hbound : ∀ m ≤ n, ∀ B : Finset (Fin n),
      subsetSum a (B ∩ initSet m) ≤ ρ (B ∩ initSet m) := by
    intro m
    induction m with
    | zero => intro _ B; simp [subsetSum, hinit0, hρ.zero]
    | succ m ih =>
      intro hm B
      have hlt : m < n := Nat.lt_of_succ_le hm
      let x : Fin n := ⟨m, hlt⟩
      by_cases hxB : x ∈ B
      · have hEq : B ∩ initSet (m + 1) = insert x (B ∩ initSet m) := by
          ext j
          simp only [Finset.mem_inter, hinit_succ m hlt, Finset.mem_insert]
          constructor
          · rintro ⟨hjB, rfl | hj⟩
            · left; rfl
            · right; exact ⟨hjB, hj⟩
          · rintro (rfl | ⟨hjB, hj⟩)
            · exact ⟨hxB, Or.inl rfl⟩
            · exact ⟨hjB, Or.inr hj⟩
        have hxnot : x ∉ B ∩ initSet m := fun h => hnotmem m hlt (Finset.mem_inter.mp h).2
        rw [hEq, subsetSum, Finset.sum_insert hxnot]
        change a x + subsetSum a (B ∩ initSet m) ≤ ρ (insert x (B ∩ initSet m))
        have hih := ih (Nat.le_of_lt hlt) B
        have hunion : insert x (B ∩ initSet m) ∪ initSet m = initSet (m + 1) := by
          rw [hinit_succ m hlt]
          ext j
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_inter]
          tauto
        have hinter : insert x (B ∩ initSet m) ∩ initSet m = B ∩ initSet m := by
          ext j
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | ⟨hjB, hj⟩, hj'⟩
            · exact (hnotmem m hlt hj').elim
            · exact ⟨hjB, hj⟩
          · rintro ⟨hjB, hj⟩
            exact ⟨Or.inr ⟨hjB, hj⟩, hj⟩
        have hsub := hρ.submod (insert x (B ∩ initSet m)) (initSet m)
        rw [hunion, hinter] at hsub
        have hms := hmono_step m hlt
        have hax : a x = ρ (initSet (m + 1)) - ρ (initSet m) := ha_app x
        omega
      · have hEq : B ∩ initSet (m + 1) = B ∩ initSet m := by
          ext j
          simp only [Finset.mem_inter, hinit_succ m hlt, Finset.mem_insert]
          constructor
          · rintro ⟨hjB, rfl | hj⟩
            · exact (hxB hjB).elim
            · exact ⟨hjB, hj⟩
          · rintro ⟨hjB, hj⟩
            exact ⟨hjB, Or.inr hj⟩
        rw [hEq]
        exact ih (Nat.le_of_lt hlt) B
  refine ⟨a, ?_, ?_⟩
  · have h := hsum_init n le_rfl
    simpa [expSum, subsetSum, hinitn] using h
  · intro B
    have h := hbound n le_rfl B
    simpa [hinitn] using h

def IsTight (ρ : Finset (Fin n) → ℕ) (a : Exponent n) (C : Finset (Fin n)) : Prop :=
  subsetSum a C = ρ C

lemma isTight_empty {ρ : Finset (Fin n) → ℕ} (hρ : IsRankFn ρ) (a : Exponent n) :
    IsTight ρ a ∅ := by
  simp [IsTight, subsetSum, hρ.zero]

lemma isTight_univ {ρ : Finset (Fin n) → ℕ} {a : Exponent n} (ha : a ∈ BaseSet ρ) :
    IsTight ρ a Finset.univ :=
  ha.1

lemma isTight_union_and_inter {ρ : Finset (Fin n) → ℕ} (hρ : IsRankFn ρ)
    {a : Exponent n} (ha : a ∈ BaseSet ρ) {C D : Finset (Fin n)}
    (hC : IsTight ρ a C) (hD : IsTight ρ a D) :
    IsTight ρ a (C ∪ D) ∧ IsTight ρ a (C ∩ D) := by
  have hsub := hρ.submod C D
  have hsum := subsetSum_union_add_inter a C D
  have h1 := ha.2 (C ∪ D)
  have h2 := ha.2 (C ∩ D)
  unfold IsTight at hC hD ⊢
  omega

lemma isTight_union {ρ : Finset (Fin n) → ℕ} (hρ : IsRankFn ρ)
    {a : Exponent n} (ha : a ∈ BaseSet ρ) {C D : Finset (Fin n)}
    (hC : IsTight ρ a C) (hD : IsTight ρ a D) :
    IsTight ρ a (C ∪ D) :=
  (isTight_union_and_inter hρ ha hC hD).1

lemma isTight_inter {ρ : Finset (Fin n) → ℕ} (hρ : IsRankFn ρ)
    {a : Exponent n} (ha : a ∈ BaseSet ρ) {C D : Finset (Fin n)}
    (hC : IsTight ρ a C) (hD : IsTight ρ a D) :
    IsTight ρ a (C ∩ D) :=
  (isTight_union_and_inter hρ ha hC hD).2

lemma isTight_biUnion {α : Type*} [DecidableEq α] {ρ : Finset (Fin n) → ℕ} (hρ : IsRankFn ρ)
    {a : Exponent n} (ha : a ∈ BaseSet ρ) (S : Finset α) (f : α → Finset (Fin n))
    (hf : ∀ x ∈ S, IsTight ρ a (f x)) :
    IsTight ρ a (S.biUnion f) := by
  induction S using Finset.induction_on with
  | empty => simpa using isTight_empty hρ a
  | @insert x S hx ih =>
    rw [Finset.biUnion_insert]
    exact isTight_union hρ ha (hf x (Finset.mem_insert_self x S))
      (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))

noncomputable def depSet (ρ : Finset (Fin n) → ℕ) (a : Exponent n) (p : Fin n) : Finset (Fin n) :=
  by classical exact Finset.univ.filter (fun q => ∀ C : Finset (Fin n), IsTight ρ a C → p ∈ C → q ∈ C)

lemma mem_depSet {ρ : Finset (Fin n) → ℕ} {a : Exponent n} {p q : Fin n} :
    q ∈ depSet ρ a p ↔ ∀ C : Finset (Fin n), IsTight ρ a C → p ∈ C → q ∈ C := by
  classical simp [depSet]

lemma self_mem_depSet (ρ : Finset (Fin n) → ℕ) (a : Exponent n) (p : Fin n) :
    p ∈ depSet ρ a p :=
  mem_depSet.mpr fun _ _ hp => hp

lemma isTight_depSet {ρ : Finset (Fin n) → ℕ} (hρ : IsRankFn ρ)
    {a : Exponent n} (ha : a ∈ BaseSet ρ) (p : Fin n) :
    IsTight ρ a (depSet ρ a p) := by
  classical
  let 𝒯 : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun C => IsTight ρ a C ∧ p ∈ C)
  have h𝒯ne : 𝒯.Nonempty := ⟨Finset.univ, by simp [𝒯, isTight_univ ha]⟩
  have hinf_eq : depSet ρ a p = 𝒯.inf' h𝒯ne id := by
    ext q
    rw [mem_depSet, Finset.mem_inf']
    simp [𝒯]
  rw [hinf_eq]
  have hgen : ∀ (ℱ : Finset (Finset (Fin n))) (hℱ : ℱ.Nonempty),
      (∀ C ∈ ℱ, IsTight ρ a C) → IsTight ρ a (ℱ.inf' hℱ id) := by
    intro ℱ
    induction ℱ using Finset.induction_on with
    | empty => intro hℱ; exact (Finset.not_nonempty_empty hℱ).elim
    | @insert C ℱ hC ih =>
      intro _ hall
      by_cases hℱne : ℱ.Nonempty
      · rw [Finset.inf'_insert hℱne]
        exact isTight_inter hρ ha (hall C (Finset.mem_insert_self C ℱ))
          (ih hℱne fun D hD => hall D (Finset.mem_insert_of_mem hD))
      · rw [Finset.not_nonempty_iff_eq_empty] at hℱne
        subst hℱne
        simpa using hall C (Finset.mem_singleton_self C)
  exact hgen 𝒯 h𝒯ne fun C hC => (Finset.mem_filter.mp hC).2.1

lemma depSet_subset_of_mem {ρ : Finset (Fin n) → ℕ} (hρ : IsRankFn ρ)
    {a : Exponent n} (ha : a ∈ BaseSet ρ) {p q : Fin n} (hq : q ∈ depSet ρ a p) :
    depSet ρ a q ⊆ depSet ρ a p := by
  intro r hr
  exact mem_depSet.mp hr (depSet ρ a p) (isTight_depSet hρ ha p) hq

lemma swapVec_mem_baseSet_iff {ρ : Finset (Fin n) → ℕ}
    {a : Exponent n} (ha : a ∈ BaseSet ρ) {p q : Fin n} (hq : 0 < a q) :
    swapVec a q p ∈ BaseSet ρ ↔ q ∈ depSet ρ a p := by
  rw [mem_depSet]
  constructor
  · intro hswap C hC hpC
    by_contra hqC
    have h1 := subsetSum_swapVec_add a q p hq C
    have h2 := hswap.2 C
    simp only [hqC, ↓reduceIte, hpC] at h1
    unfold IsTight at hC
    omega
  · intro hdep
    refine ⟨?_, ?_⟩
    · rw [expSum_swapVec a q p hq, ha.1]
    · intro C
      have h1 := subsetSum_swapVec_add a q p hq C
      have h2 := ha.2 C
      by_cases hpC : p ∈ C
      · by_cases hqC : q ∈ C
        · simp only [hqC, hpC, ↓reduceIte] at h1; omega
        · simp only [hqC, hpC, ↓reduceIte] at h1
          have hne : subsetSum a C ≠ ρ C := fun hEq => hqC (hdep C hEq hpC)
          omega
      · by_cases hqC : q ∈ C <;> simp only [hqC, hpC, ↓reduceIte] at h1 <;> omega

lemma isPolymatroidalSet_baseFinset {ρ : Finset (Fin n) → ℕ} (hρ : IsRankFn ρ) :
    IsPolymatroidalSet (baseFinset ρ) := by
  refine ⟨⟨ρ Finset.univ, fun a ha => (mem_baseFinset.mp ha).1⟩, ?_⟩
  intro a ha b hb q hq
  rw [mem_baseFinset] at ha hb
  have haq : 0 < a q := by omega
  classical
  let ℱ : Finset (Finset (Fin n)) := Finset.univ.filter (fun C => IsTight ρ a C ∧ q ∉ C)
  let M : Finset (Fin n) := ℱ.biUnion id
  have hM_tight : IsTight ρ a M :=
    isTight_biUnion hρ ha ℱ id (fun C hC => (Finset.mem_filter.mp hC).2.1)
  have hqM : q ∉ M := by
    simp only [M, Finset.mem_biUnion, id_eq, not_exists, not_and]
    intro C hC
    exact (Finset.mem_filter.mp hC).2.2
  have hex : ∃ p : Fin n, p ∉ M ∧ a p < b p := by
    by_contra hall
    push Not at hall
    have hlt : subsetSum b Mᶜ < subsetSum a Mᶜ := by
      apply Finset.sum_lt_sum
      · intro p hp; exact hall p (Finset.mem_compl.mp hp)
      · exact ⟨q, Finset.mem_compl.mpr hqM, hq⟩
    have ha_split : subsetSum a M + subsetSum a Mᶜ = expSum a := by
      simpa [expSum, subsetSum] using Finset.sum_add_sum_compl M (fun j => a j)
    have hb_split : subsetSum b M + subsetSum b Mᶜ = expSum b := by
      simpa [expSum, subsetSum] using Finset.sum_add_sum_compl M (fun j => b j)
    have hbM : subsetSum b M ≤ ρ M := hb.2 M
    have ha1 := ha.1
    have hb1 := hb.1
    unfold IsTight at hM_tight
    omega
  rcases hex with ⟨p, hpM, hapb⟩
  refine ⟨p, hapb, ?_⟩
  rw [mem_baseFinset]
  change swapVec a q p ∈ BaseSet ρ
  rw [swapVec_mem_baseSet_iff ha haq, mem_depSet]
  intro C hC hpC
  by_contra hqC
  have hCℱ : C ∈ ℱ := by simp [ℱ, hC, hqC]
  exact hpM (Finset.mem_biUnion.mpr ⟨C, hCℱ, hpC⟩)

def rankFn (U : Finset (Exponent n)) (A : Finset (Fin n)) : ℕ :=
  U.sup (fun a => subsetSum a A)

lemma subsetSum_le_rankFn {U : Finset (Exponent n)} {a : Exponent n} (ha : a ∈ U)
    (A : Finset (Fin n)) : subsetSum a A ≤ rankFn U A :=
  Finset.le_sup (f := fun x => subsetSum x A) ha

lemma exists_eq_rankFn {U : Finset (Exponent n)} (hne : U.Nonempty) (A : Finset (Fin n)) :
    ∃ a ∈ U, subsetSum a A = rankFn U A := by
  obtain ⟨a, haU, hmax⟩ := Finset.exists_max_image U (fun x => subsetSum x A) hne
  refine ⟨a, haU, le_antisymm (subsetSum_le_rankFn haU A) ?_⟩
  exact Finset.sup_le fun b hb => hmax b hb

lemma symm_exchange_of_isPolymatroidalSet {U : Finset (Exponent n)}
    (hU : IsPolymatroidalSet U) :
    ∀ a ∈ U, ∀ b ∈ U, ∀ j : Fin n, a j < b j →
      ∃ i : Fin n, b i < a i ∧ swapVec a i j ∈ U := by
  rcases hU with ⟨⟨d, hd⟩, hexch⟩
  have hstrong : ∀ m : ℕ, ∀ a ∈ U, ∀ b ∈ U, posDiff b a = m →
      ∀ j : Fin n, a j < b j → ∃ i : Fin n, b i < a i ∧ swapVec a i j ∈ U := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro a ha b hb hm j hj
      have hsum : expSum a = expSum b := by unfold expSum; rw [hd a ha, hd b hb]
      by_cases hother : ∃ k : Fin n, k ≠ j ∧ a k < b k
      · rcases hother with ⟨k, hkj, hakbk⟩
        obtain ⟨i, hbi, hb'⟩ := hexch b hb a ha k hakbk
        change swapVec b k i ∈ U at hb'
        have hpd : posDiff (swapVec b k i) a + 1 = posDiff b a :=
          posDiff_swapVec_left hakbk hbi
        have hij : i ≠ j := by intro h; subst h; omega
        have hb'j : a j < swapVec b k i j := by
          rw [swapVec_apply]
          simp only [hkj, hij, ↓reduceIte]; omega
        obtain ⟨i', hi', hswap⟩ :=
          ih (posDiff (swapVec b k i) a) (by omega) a ha (swapVec b k i) hb' rfl j hb'j
        refine ⟨i', ?_, hswap⟩
        rw [swapVec_apply] at hi'
        by_cases hki' : k = i'
        · subst hki'; simp only [↓reduceIte] at hi'; omega
        · by_cases hii' : i = i'
          · subst hii'; exact hbi
          · simp only [hki', hii', ↓reduceIte] at hi'; omega
      · push Not at hother
        by_cases hge2 : a j + 2 ≤ b j
        · obtain ⟨i, hbi, hb'⟩ := hexch b hb a ha j hj
          change swapVec b j i ∈ U at hb'
          have hpd : posDiff (swapVec b j i) a + 1 = posDiff b a :=
            posDiff_swapVec_left hj hbi
          have hij : i ≠ j := by intro h; subst h; omega
          have hb'j : a j < swapVec b j i j := by
            rw [swapVec_apply]
            simp only [hij, ↓reduceIte]; omega
          obtain ⟨i', hi', hswap⟩ :=
            ih (posDiff (swapVec b j i) a) (by omega) a ha (swapVec b j i) hb' rfl j hb'j
          refine ⟨i', ?_, hswap⟩
          rw [swapVec_apply] at hi'
          by_cases hji' : j = i'
          · subst hji'; simp only [↓reduceIte] at hi'; omega
          · by_cases hii' : i = i'
            · subst hii'; exact hbi
            · simp only [hji', hii', ↓reduceIte] at hi'; omega
        · have hbj : b j = a j + 1 := by omega
          have hpd1 : posDiff b a = 1 := by
            rw [posDiff, Finset.sum_eq_single j]
            · omega
            · intro k _ hkj; have := hother k hkj; omega
            · intro h; exact (h (Finset.mem_univ j)).elim
          have hpd_ab : posDiff a b = 1 := by rw [posDiff_symm hsum, hpd1]
          have hex_i : ∃ i : Fin n, b i < a i := by
            by_contra hall
            push Not at hall
            have h0 : posDiff a b = 0 :=
              Finset.sum_eq_zero fun v _ => by have := hall v; omega
            omega
          rcases hex_i with ⟨i, hbi⟩
          refine ⟨i, hbi, ?_⟩
          have heq : swapVec a i j = b := by
            have hterm : ∀ v ≠ i, a v ≤ b v := by
              intro v hvi
              by_contra hlt
              push Not at hlt
              have h2 : (a i - b i) + (a v - b v) ≤ posDiff a b := by
                have hsub : ({i, v} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
                have hle := Finset.sum_le_sum_of_subset (f := fun x => a x - b x) hsub
                rw [Finset.sum_pair hvi.symm] at hle
                exact hle
              omega
            have hai : a i = b i + 1 := by
              have hle : a i - b i ≤ posDiff a b :=
                Finset.single_le_sum (f := fun v => a v - b v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              omega
            ext v
            rw [swapVec_apply]
            by_cases hvi : v = i
            · subst hvi
              have hji : j ≠ v := by intro h; subst h; omega
              simp [hji]; omega
            · by_cases hvj : v = j
              · subst hvj
                have hij : i ≠ v := by intro h; subst h; omega
                simp [hij]; omega
              · have h1 := hother v hvj
                have h2 := hterm v hvi
                have hij : i ≠ v := fun h => hvi h.symm
                have hji : j ≠ v := fun h => hvj h.symm
                simp [hij, hji]; omega
          rw [heq]; exact hb
  intro a ha b hb j hj
  exact hstrong (posDiff b a) a ha b hb rfl j hj

lemma isRankFn_rankFn {U : Finset (Exponent n)} (hne : U.Nonempty)
    (hU : IsPolymatroidalSet U) : IsRankFn (rankFn U) := by
  rcases hU with ⟨⟨d, hd⟩, hexch⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold rankFn
    apply le_antisymm
    · exact Finset.sup_le fun _ _ => by simp [subsetSum]
    · exact Nat.zero_le _
  · intro A B hAB
    unfold rankFn
    exact Finset.sup_le fun a ha =>
      le_trans (subsetSum_mono_set a hAB) (subsetSum_le_rankFn ha B)
  · intro A B
    let U1 := U.filter (fun a => subsetSum a (A ∩ B) = rankFn U (A ∩ B))
    have hU1ne : U1.Nonempty := by
      obtain ⟨a, haU, haeq⟩ := exists_eq_rankFn hne (A ∩ B)
      exact ⟨a, Finset.mem_filter.mpr ⟨haU, haeq⟩⟩
    let M := U1.sup (fun a => subsetSum a (A ∪ B))
    let U2 := U1.filter (fun a => subsetSum a (A ∪ B) = M)
    have hU2ne : U2.Nonempty := by
      obtain ⟨a, haU1, hmax⟩ := Finset.exists_max_image U1 (fun x => subsetSum x (A ∪ B)) hU1ne
      refine ⟨a, Finset.mem_filter.mpr ⟨haU1, le_antisymm ?_ ?_⟩⟩
      · exact Finset.le_sup (f := fun x => subsetSum x (A ∪ B)) haU1
      · exact Finset.sup_le fun b hb => hmax b hb
    have hM_eq : M = rankFn U (A ∪ B) := by
      apply le_antisymm
      · exact Finset.sup_le fun a ha =>
          subsetSum_le_rankFn (Finset.mem_filter.mp ha).1 (A ∪ B)
      · by_contra hlt
        push Not at hlt
        let U3 := U.filter (fun b => M < subsetSum b (A ∪ B))
        have hU3ne : U3.Nonempty := by
          obtain ⟨b, hbU, hbeq⟩ := exists_eq_rankFn hne (A ∪ B)
          exact ⟨b, Finset.mem_filter.mpr ⟨hbU, by omega⟩⟩
        obtain ⟨⟨a, b⟩, hab, hmin⟩ :=
          Finset.exists_min_image (U2 ×ˢ U3) (fun p => posDiff p.1 p.2) (hU2ne.product hU3ne)
        have haU2 : a ∈ U2 := (Finset.mem_product.mp hab).1
        have hbU3 : b ∈ U3 := (Finset.mem_product.mp hab).2
        have haU1 : a ∈ U1 := (Finset.mem_filter.mp haU2).1
        have haM : subsetSum a (A ∪ B) = M := (Finset.mem_filter.mp haU2).2
        have haU : a ∈ U := (Finset.mem_filter.mp haU1).1
        have haAB : subsetSum a (A ∩ B) = rankFn U (A ∩ B) := (Finset.mem_filter.mp haU1).2
        have hbU : b ∈ U := (Finset.mem_filter.mp hbU3).1
        have hbM : M < subsetSum b (A ∪ B) := (Finset.mem_filter.mp hbU3).2
        have hcomp : subsetSum b (A ∪ B)ᶜ < subsetSum a (A ∪ B)ᶜ := by
          have hs1 : subsetSum a (A ∪ B) + subsetSum a (A ∪ B)ᶜ = expSum a := by
            simpa [expSum, subsetSum] using Finset.sum_add_sum_compl (A ∪ B) (fun j => a j)
          have hs2 : subsetSum b (A ∪ B) + subsetSum b (A ∪ B)ᶜ = expSum b := by
            simpa [expSum, subsetSum] using Finset.sum_add_sum_compl (A ∪ B) (fun j => b j)
          have hda : expSum a = d := hd a haU
          have hdb : expSum b = d := hd b hbU
          omega
        have hex_i : ∃ i ∈ (A ∪ B)ᶜ, b i < a i := by
          by_contra hall
          push Not at hall
          have hle := Finset.sum_le_sum hall
          change subsetSum a (A ∪ B)ᶜ ≤ subsetSum b (A ∪ B)ᶜ at hle
          omega
        rcases hex_i with ⟨i, hi_compl, hbi⟩
        have hi_not_union : i ∉ A ∪ B := Finset.mem_compl.mp hi_compl
        have hi_not_inter : i ∉ A ∩ B := fun h => hi_not_union (Finset.inter_subset_union h)
        obtain ⟨j, haj, ha'U⟩ := hexch a haU b hbU i hbi
        change swapVec a i j ∈ U at ha'U
        have hai_pos : 0 < a i := by omega
        have ha'_inter : subsetSum (swapVec a i j) (A ∩ B) = rankFn U (A ∩ B) := by
          have h1 := subsetSum_swapVec_add a i j hai_pos (A ∩ B)
          have h2 := subsetSum_le_rankFn ha'U (A ∩ B)
          simp only [hi_not_inter, ↓reduceIte] at h1
          omega
        have ha'U1 : swapVec a i j ∈ U1 := Finset.mem_filter.mpr ⟨ha'U, ha'_inter⟩
        have h1 := subsetSum_swapVec_add a i j hai_pos (A ∪ B)
        simp only [hi_not_union, ↓reduceIte] at h1
        by_cases hj_union : j ∈ A ∪ B
        · simp only [hj_union, ↓reduceIte] at h1
          have hleM : subsetSum (swapVec a i j) (A ∪ B) ≤ M :=
            Finset.le_sup (f := fun x => subsetSum x (A ∪ B)) ha'U1
          omega
        · simp only [hj_union, ↓reduceIte] at h1
          have ha'U2 : swapVec a i j ∈ U2 := Finset.mem_filter.mpr ⟨ha'U1, by omega⟩
          have hpd := posDiff_swapVec_left hbi haj
          have hle := hmin (swapVec a i j, b) (Finset.mem_product.mpr ⟨ha'U2, hbU3⟩)
          dsimp at hle
          omega
    obtain ⟨a, haU2⟩ := hU2ne
    have haU1 : a ∈ U1 := (Finset.mem_filter.mp haU2).1
    have haU : a ∈ U := (Finset.mem_filter.mp haU1).1
    have h1 : subsetSum a (A ∩ B) = rankFn U (A ∩ B) := (Finset.mem_filter.mp haU1).2
    have h2 : subsetSum a (A ∪ B) = rankFn U (A ∪ B) := (Finset.mem_filter.mp haU2).2.trans hM_eq
    have h3 := subsetSum_union_add_inter a A B
    have hA := subsetSum_le_rankFn haU A
    have hB := subsetSum_le_rankFn haU B
    omega

lemma exchange_trans {U : Finset (Exponent n)} (hU : IsPolymatroidalSet U)
    {a : Exponent n} {p q r : Fin n}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (haq : 0 < a q) (har : 0 < a r)
    (hu : swapVec a q p ∈ U) (hv : swapVec a r q ∈ U) :
    swapVec a r p ∈ U := by
  let u := swapVec a q p
  let v := swapVec a r q
  have hvr : v r < u r := by
    simp only [u, v, swapVec_apply, hqr, hpr, ↓reduceIte]
    omega
  obtain ⟨j, hujvj, hw⟩ := hU.2 u hu v hv r hvr
  change swapVec u r j ∈ U at hw
  have hjq : j = q := by
    by_contra hne
    have h1 : u j = (a j - if q = j then 1 else 0) + (if p = j then 1 else 0) :=
      swapVec_apply a q p j
    have h2 : v j = (a j - if r = j then 1 else 0) + (if q = j then 1 else 0) :=
      swapVec_apply a r q j
    have hqj : q ≠ j := fun h => hne h.symm
    simp only [hqj, ↓reduceIte] at h1 h2
    omega
  rcases hjq with rfl
  have heq : swapVec u r j = swapVec a r p := by
    ext k
    simp only [u, swapVec_apply]
    by_cases hkj : k = j
    · subst hkj
      have hpk : p ≠ k := hpq
      have hrk : r ≠ k := hqr.symm
      simp [hpk, hrk]; omega
    · by_cases hkr : k = r
      · subst hkr
        have hjk : j ≠ k := hqr
        have hpk : p ≠ k := hpr
        simp [hjk, hpk]
      · by_cases hkp : k = p
        · subst hkp
          have hjk : j ≠ k := hpq.symm
          have hrk : r ≠ k := hpr.symm
          simp [hjk, hrk]
        · have hjk : j ≠ k := fun h => hkj h.symm
          have hrk : r ≠ k := fun h => hkr h.symm
          have hpk : p ≠ k := fun h => hkp h.symm
          simp [hjk, hrk, hpk]
  rw [← heq]
  exact hw

lemma no_outgoing_swap_imp_max {U : Finset (Exponent n)} (hU : IsPolymatroidalSet U)
    {a : Exponent n} (ha : a ∈ U) (R : Finset (Fin n))
    (hno : ∀ p ∈ R, ∀ q ∉ R, 0 < a q → swapVec a q p ∉ U) :
    subsetSum a R = rankFn U R := by
  have hsymm := symm_exchange_of_isPolymatroidalSet hU
  rcases hU with ⟨⟨d, hd⟩, hexch⟩
  apply le_antisymm (subsetSum_le_rankFn ha R)
  by_contra hlt
  push Not at hlt
  let V := U.filter (fun b => subsetSum a R < subsetSum b R)
  have hVne : V.Nonempty := by
    obtain ⟨b, hbU, hbeq⟩ := exists_eq_rankFn ⟨a, ha⟩ R
    exact ⟨b, Finset.mem_filter.mpr ⟨hbU, by omega⟩⟩
  obtain ⟨b, hbV, hmin⟩ := Finset.exists_min_image V (fun b => posDiff b a) hVne
  have hbU : b ∈ U := (Finset.mem_filter.mp hbV).1
  have hbgt : subsetSum a R < subsetSum b R := (Finset.mem_filter.mp hbV).2
  have hsum : expSum a = expSum b := by unfold expSum; rw [hd a ha, hd b hbU]
  have hout_le : ∀ p' ∉ R, b p' ≤ a p' := by
    intro p' hp'R
    by_contra hlt'
    push Not at hlt'
    obtain ⟨q', hq', hb'U⟩ := hexch b hbU a ha p' hlt'
    change swapVec b p' q' ∈ U at hb'U
    have hpd := posDiff_swapVec_left hlt' hq'
    have hb'R : subsetSum a R < subsetSum (swapVec b p' q') R := by
      have h1 := subsetSum_swapVec_add b p' q' (by omega) R
      simp only [hp'R, ↓reduceIte] at h1
      omega
    have hle := hmin (swapVec b p' q') (Finset.mem_filter.mpr ⟨hb'U, hb'R⟩)
    omega
  have hin_ge : ∀ k ∈ R, a k ≤ b k := by
    intro k hkR
    by_contra hlt'
    push Not at hlt'
    obtain ⟨r, har, hb'U⟩ := hsymm b hbU a ha k hlt'
    have hrR : r ∈ R := by
      by_contra hrnot
      have := hout_le r hrnot
      omega
    have hpd := posDiff_swapVec_left har hlt'
    have hb'R : subsetSum a R < subsetSum (swapVec b r k) R := by
      have h1 := subsetSum_swapVec_add b r k (by omega) R
      simp only [hrR, hkR, ↓reduceIte] at h1
      omega
    have hle := hmin (swapVec b r k) (Finset.mem_filter.mpr ⟨hb'U, hb'R⟩)
    omega
  have hdiff1 : subsetSum b R = subsetSum a R + 1 := by
    by_contra hne1
    have hge2 : subsetSum a R + 2 ≤ subsetSum b R := by omega
    have hex_p : ∃ p ∈ R, a p < b p := by
      by_contra hall; push Not at hall
      have := Finset.sum_le_sum hall
      change subsetSum b R ≤ subsetSum a R at this; omega
    rcases hex_p with ⟨p, hpR, hap⟩
    obtain ⟨q, hq, hb'U⟩ := hexch b hbU a ha p hap
    change swapVec b p q ∈ U at hb'U
    have hpd := posDiff_swapVec_left hap hq
    have hb'R : subsetSum a R < subsetSum (swapVec b p q) R := by
      have h1 := subsetSum_swapVec_add b p q (by omega) R
      simp only [hpR, ↓reduceIte] at h1
      omega
    have hle := hmin (swapVec b p q) (Finset.mem_filter.mpr ⟨hb'U, hb'R⟩)
    omega
  have hcompl_diff : subsetSum a Rᶜ = subsetSum b Rᶜ + 1 := by
    have hs1 : subsetSum a R + subsetSum a Rᶜ = expSum a := by
      simpa [expSum, subsetSum] using Finset.sum_add_sum_compl R (fun j => a j)
    have hs2 : subsetSum b R + subsetSum b Rᶜ = expSum b := by
      simpa [expSum, subsetSum] using Finset.sum_add_sum_compl R (fun j => b j)
    omega
  have hex_p : ∃ p ∈ R, a p < b p := by
    by_contra hall; push Not at hall
    have := Finset.sum_le_sum hall
    change subsetSum b R ≤ subsetSum a R at this; omega
  rcases hex_p with ⟨p, hpR, hap⟩
  have hex_q : ∃ q ∈ Rᶜ, b q < a q := by
    by_contra hall; push Not at hall
    have := Finset.sum_le_sum hall
    change subsetSum a Rᶜ ≤ subsetSum b Rᶜ at this; omega
  rcases hex_q with ⟨q, hqRc, hbq⟩
  have hqR : q ∉ R := Finset.mem_compl.mp hqRc
  have heq : swapVec a q p = b := by
    have hpd_ba : posDiff b a = 1 := by
      have h1 : posDiff b a = ∑ j ∈ R, (b j - a j) + ∑ j ∈ Rᶜ, (b j - a j) := by
        simpa [posDiff] using (Finset.sum_add_sum_compl R (fun j => b j - a j)).symm
      have h2 : ∑ j ∈ Rᶜ, (b j - a j) = 0 :=
        Finset.sum_eq_zero fun j hj => by have := hout_le j (Finset.mem_compl.mp hj); omega
      have h3 : ∑ j ∈ R, (b j - a j) + subsetSum a R = subsetSum b R := by
        rw [subsetSum, subsetSum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j hj => by have := hin_ge j hj; omega
      omega
    have hpd_ab : posDiff a b = 1 := by rw [posDiff_symm hsum, hpd_ba]
    have hbp : b p = a p + 1 := by
      have hle : b p - a p ≤ posDiff b a :=
        Finset.single_le_sum (f := fun j => b j - a j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
      omega
    have haq : a q = b q + 1 := by
      have hle : a q - b q ≤ posDiff a b :=
        Finset.single_le_sum (f := fun j => a j - b j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
      omega
    have hp_uniq : ∀ v ≠ p, b v ≤ a v := by
      intro v hvp
      by_contra hgt; push Not at hgt
      have hle := Finset.sum_le_sum_of_subset (f := fun x => b x - a x)
        (Finset.subset_univ ({p, v} : Finset (Fin n)))
      rw [Finset.sum_pair hvp.symm] at hle
      change (b p - a p) + (b v - a v) ≤ posDiff b a at hle
      omega
    have hq_uniq : ∀ v ≠ q, a v ≤ b v := by
      intro v hvq
      by_contra hgt; push Not at hgt
      have hle := Finset.sum_le_sum_of_subset (f := fun x => a x - b x)
        (Finset.subset_univ ({q, v} : Finset (Fin n)))
      rw [Finset.sum_pair hvq.symm] at hle
      change (a q - b q) + (a v - b v) ≤ posDiff a b at hle
      omega
    ext v
    rw [swapVec_apply]
    by_cases hvq : v = q
    · subst hvq
      have hpv : p ≠ v := fun h => hqR (h ▸ hpR)
      simp [hpv]; omega
    · by_cases hvp : v = p
      · subst hvp
        have hqv : q ≠ v := fun h => hqR (h ▸ hpR)
        simp [hqv]; omega
      · have h1 := hp_uniq v hvp
        have h2 := hq_uniq v hvq
        have hqv : q ≠ v := fun h => hvq h.symm
        have hpv : p ≠ v := fun h => hvp h.symm
        simp [hqv, hpv]; omega
  exact hno p hpR q hqR (by omega) (heq.symm ▸ hbU)

lemma mem_iff_mem_baseSet_rankFn {U : Finset (Exponent n)} (hne : U.Nonempty)
    (hU : IsPolymatroidalSet U) (x : Exponent n) :
    x ∈ U ↔ x ∈ BaseSet (rankFn U) := by
  have hd_eq : ∀ a ∈ U, expSum a = rankFn U Finset.univ := by
    rcases hU.1 with ⟨d, hd⟩
    have hdu : rankFn U Finset.univ = d := by
      apply le_antisymm
      · exact Finset.sup_le fun a ha => by simpa [subsetSum, expSum] using (hd a ha).le
      · obtain ⟨a0, ha0⟩ := hne
        have := subsetSum_le_rankFn ha0 Finset.univ
        simpa [subsetSum, expSum, hd a0 ha0] using this
    intro a ha; rw [hdu]; exact hd a ha
  constructor
  · intro hx
    exact ⟨hd_eq x hx, fun A => subsetSum_le_rankFn hx A⟩
  · intro hx
    obtain ⟨a, haU, hmin⟩ := Finset.exists_min_image U (fun a => posDiff a x) hne
    have hsum : expSum a = expSum x := (hd_eq a haU).trans hx.1.symm
    by_cases h0 : posDiff a x = 0
    · rw [(posDiff_eq_zero_iff hsum).mp h0] at haU
      exact haU
    · exfalso
      classical
      let S : Finset (Fin n) := Finset.univ.filter (fun j => a j < x j)
      let T : Finset (Fin n) := Finset.univ.filter (fun j => x j < a j)
      have hSne : S.Nonempty := by
        have hpd : 0 < posDiff x a := by rw [posDiff_symm hsum.symm]; omega
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hzero : posDiff x a = 0 := Finset.sum_eq_zero fun j _ => by
          have hj : j ∉ S := by simp [hempty]
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
          omega
        omega
      let R : Finset (Fin n) :=
        Finset.univ.filter (fun p => p ∈ S ∨ ∃ s ∈ S, 0 < a p ∧ swapVec a p s ∈ U)
      have hSR : S ⊆ R := fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ s, Or.inl hs⟩
      by_cases hRT : (R ∩ T).Nonempty
      · rcases hRT with ⟨q, hqRT⟩
        have hqR := (Finset.mem_inter.mp hqRT).1
        have hqT := (Finset.mem_inter.mp hqRT).2
        have hqgt : x q < a q := (Finset.mem_filter.mp hqT).2
        have hqnotS : q ∉ S := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rcases (Finset.mem_filter.mp hqR).2 with hqS | ⟨s, hsS, _, hswapU⟩
        · exact hqnotS hqS
        · have hslt : a s < x s := (Finset.mem_filter.mp hsS).2
          have hpd := posDiff_swapVec_left hqgt hslt
          have hle := hmin (swapVec a q s) hswapU
          omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hRT
        have hno : ∀ p ∈ R, ∀ q ∉ R, 0 < a q → swapVec a q p ∉ U := by
          intro p hpR q hqR haq hswap
          rcases (Finset.mem_filter.mp hpR).2 with hpS | ⟨s, hsS, hap, hswap_sp⟩
          · exact hqR (Finset.mem_filter.mpr ⟨Finset.mem_univ q, Or.inr ⟨p, hpS, haq, hswap⟩⟩)
          · by_cases hsp : s = p
            · subst hsp
              exact hqR (Finset.mem_filter.mpr ⟨Finset.mem_univ q, Or.inr ⟨s, hsS, haq, hswap⟩⟩)
            · have hsq : s ≠ q := fun h => hqR (h ▸ hSR hsS)
              have hpq : p ≠ q := fun h => hqR (h ▸ hpR)
              have htr := exchange_trans hU hsp hsq hpq hap haq hswap_sp hswap
              exact hqR (Finset.mem_filter.mpr ⟨Finset.mem_univ q, Or.inr ⟨s, hsS, haq, htr⟩⟩)
        have haR : subsetSum a R = rankFn U R := no_outgoing_swap_imp_max hU haU R hno
        have hlt : subsetSum a R < subsetSum x R := by
          apply Finset.sum_lt_sum
          · intro j hjR
            have hjT : j ∉ T := fun hj => by
              have : j ∈ R ∩ T := Finset.mem_inter.mpr ⟨hjR, hj⟩
              simp [hRT] at this
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjT
            exact hjT
          · obtain ⟨s, hsS⟩ := hSne
            exact ⟨s, hSR hsS, (Finset.mem_filter.mp hsS).2⟩
        have hxR := hx.2 R
        omega

lemma noChord_swaps_mem_baseSet {ρ : Finset (Fin n) → ℕ} (hρ : IsRankFn ρ) :
    ∀ (edges : List (Fin n × Fin n)) (a : Exponent n),
      a ∈ BaseSet ρ →
      (edges.map Prod.fst ++ edges.map Prod.snd).Nodup →
      (∀ e ∈ edges, 0 < a e.2 ∧ e.2 ∈ depSet ρ a e.1) →
      (∀ (i j : ℕ) (hi : i < edges.length) (hj : j < edges.length),
        i < j → edges[j].2 ∉ depSet ρ a edges[i].1) →
      ∃ a' ∈ BaseSet ρ,
        a' + (edges.map (fun e => Finsupp.single e.2 1)).sum =
          a + (edges.map (fun e => Finsupp.single e.1 1)).sum := by
  intro edges
  induction edges with
  | nil =>
    intro a ha _ _ _
    exact ⟨a, ha, by simp⟩
  | cons e0 rest ih =>
    intro a ha hnodup hvalid hnochord
    rcases e0 with ⟨u, v⟩
    have hv_pos : 0 < a v := (hvalid (u, v) (List.mem_cons_self ..)).1
    have hv_dep : v ∈ depSet ρ a u := (hvalid (u, v) (List.mem_cons_self ..)).2
    let a1 := swapVec a v u
    have ha1 : a1 ∈ BaseSet ρ := (swapVec_mem_baseSet_iff ha hv_pos).mpr hv_dep
    have ha1_eq : a1 + Finsupp.single v 1 = a + Finsupp.single u 1 :=
      swapVec_add_single a v u hv_pos
    have hnodup_split :
        v ∉ rest.map Prod.snd ∧ (rest.map Prod.fst ++ rest.map Prod.snd).Nodup := by
      simp only [List.map_cons, List.cons_append, List.nodup_cons, List.mem_append,
        List.mem_cons, not_or, List.nodup_append] at hnodup
      rcases hnodup with ⟨_, hrest1, ⟨hv_not_snd, hrest2_nd⟩, hdisj⟩
      refine ⟨hv_not_snd, ?_⟩
      rw [List.nodup_append]
      exact ⟨hrest1, hrest2_nd, fun x hx y hy => hdisj x hx y (Or.inr hy)⟩
    rcases hnodup_split with ⟨hv_not_snd, hnodup_rest⟩
    have hnochord0 : ∀ e ∈ rest, e.2 ∉ depSet ρ a u := by
      intro e he
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp he
      have h := hnochord 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ j)
      simpa [hget] using h
    have hvalid1 : ∀ e ∈ rest, 0 < a1 e.2 ∧ e.2 ∈ depSet ρ a1 e.1 := by
      intro e he
      have hve : v ≠ e.2 := fun h => hv_not_snd (h ▸ List.mem_map_of_mem he)
      have he_orig := hvalid e (List.mem_cons_of_mem _ he)
      refine ⟨?_, ?_⟩
      · simp only [a1, swapVec_apply, hve, ↓reduceIte]; omega
      · rw [mem_depSet]
        intro C hC_a1 he1C
        by_contra he2C
        have hstep := subsetSum_swapVec_add a v u hv_pos C
        have haC := ha.2 C
        have hC_a1' : subsetSum (swapVec a v u) C = ρ C := hC_a1
        by_cases haC_tight : subsetSum a C = ρ C
        · exact he2C (mem_depSet.mp he_orig.2 C haC_tight he1C)
        · have huC : u ∈ C := by
            by_contra huC
            simp only [huC, ↓reduceIte] at hstep
            omega
          have hvC : v ∉ C := by
            by_contra hvC
            simp only [hvC, huC, ↓reduceIte] at hstep
            omega
          have haC_eq : subsetSum a C + 1 = ρ C := by
            simp only [huC, hvC, ↓reduceIte] at hstep
            omega
          let D := depSet ρ a u
          have hD_tight : IsTight ρ a D := isTight_depSet hρ ha u
          have huD : u ∈ D := self_mem_depSet ρ a u
          have he2D : e.2 ∉ D := hnochord0 e he
          have hCD_not_tight : subsetSum a (C ∩ D) + 1 ≤ ρ (C ∩ D) := by
            have hle := ha.2 (C ∩ D)
            have hne : subsetSum a (C ∩ D) ≠ ρ (C ∩ D) := by
              intro hEq
              have hvCD : v ∈ C ∩ D := mem_depSet.mp hv_dep (C ∩ D) hEq (Finset.mem_inter.mpr ⟨huC, huD⟩)
              exact hvC (Finset.mem_inter.mp hvCD).1
            omega
          have hsub := hρ.submod C D
          have hsum := subsetSum_union_add_inter a C D
          have hCuD_le := ha.2 (C ∪ D)
          unfold IsTight at hD_tight
          have hCuD_tight : IsTight ρ a (C ∪ D) := by unfold IsTight; omega
          have he2CuD : e.2 ∈ C ∪ D :=
            mem_depSet.mp he_orig.2 (C ∪ D) hCuD_tight (Finset.mem_union_left D he1C)
          rcases Finset.mem_union.mp he2CuD with h | h
          · exact he2C h
          · exact he2D h
    have hnochord1 : ∀ (i j : ℕ) (hi : i < rest.length) (hj : j < rest.length),
        i < j → rest[j].2 ∉ depSet ρ a1 rest[i].1 := by
      intro i j hi hj hij
      have hnc := hnochord (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij)
      simp only [List.getElem_cons_succ] at hnc
      rw [mem_depSet] at hnc ⊢
      push Not at hnc ⊢
      rcases hnc with ⟨C, hC_a, hiC, hjC⟩
      by_cases hcase : v ∉ C ∨ u ∈ C
      · refine ⟨C, ?_, hiC, hjC⟩
        have hstep := subsetSum_swapVec_add a v u hv_pos C
        have ha1C : subsetSum (swapVec a v u) C ≤ ρ C := ha1.2 C
        unfold IsTight at hC_a ⊢
        change subsetSum (swapVec a v u) C = ρ C
        rcases hcase with hvC | huC
        · simp only [hvC, ↓reduceIte] at hstep; split_ifs at hstep <;> omega
        · simp only [huC, ↓reduceIte] at hstep; split_ifs at hstep <;> omega
      · push Not at hcase
        rcases hcase with ⟨hvC, huC⟩
        let D := depSet ρ a u
        have hD_tight : IsTight ρ a D := isTight_depSet hρ ha u
        have hCuD_a : IsTight ρ a (C ∪ D) := isTight_union hρ ha hC_a hD_tight
        have huCuD : u ∈ C ∪ D := Finset.mem_union_right C (self_mem_depSet ρ a u)
        have hvCuD : v ∈ C ∪ D := Finset.mem_union_left D hvC
        have hCuD_a1 : IsTight ρ a1 (C ∪ D) := by
          have hstep := subsetSum_swapVec_add a v u hv_pos (C ∪ D)
          simp only [hvCuD, huCuD, ↓reduceIte] at hstep
          unfold IsTight at hCuD_a ⊢
          change subsetSum (swapVec a v u) (C ∪ D) = ρ (C ∪ D)
          omega
        have hjD : rest[j].2 ∉ D := hnochord0 rest[j] (List.getElem_mem hj)
        refine ⟨C ∪ D, hCuD_a1, Finset.mem_union_left D hiC, ?_⟩
        simp [hjC, hjD]
    obtain ⟨a', ha', heq'⟩ := ih a1 ha1 hnodup_rest hvalid1 hnochord1
    refine ⟨a', ha', ?_⟩
    simp only [List.map_cons, List.sum_cons]
    calc
      a' + (Finsupp.single v 1 + (rest.map (fun e => Finsupp.single e.2 1)).sum)
        = (a' + (rest.map (fun e => Finsupp.single e.2 1)).sum) + Finsupp.single v 1 := by abel
      _ = (a1 + (rest.map (fun e => Finsupp.single e.1 1)).sum) + Finsupp.single v 1 := by rw [heq']
      _ = (a1 + Finsupp.single v 1) + (rest.map (fun e => Finsupp.single e.1 1)).sum := by abel
      _ = (a + Finsupp.single u 1) + (rest.map (fun e => Finsupp.single e.1 1)).sum := by rw [ha1_eq]
      _ = a + (Finsupp.single u 1 + (rest.map (fun e => Finsupp.single e.1 1)).sum) := by abel

lemma shortest_path_props {α : Type*} (S T : Finset α) (edge : α → α → Prop)
    (hex : ∃ L : List α, ∃ (hne : L ≠ []), L.head hne ∈ S ∧ L.getLast hne ∈ T ∧
      ∀ (k : ℕ) (hk : k + 1 < L.length), edge L[k] L[k + 1]) :
    ∃ (L : List α) (hne : L ≠ []),
      L.head hne ∈ S ∧ L.getLast hne ∈ T ∧
      (∀ (k : ℕ) (hk : k + 1 < L.length), edge L[k] L[k + 1]) ∧
      L.Nodup ∧
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i + 2 ≤ j → ¬ edge L[i] L[j]) := by
  classical
  let Valid : List α → Prop := fun L =>
    ∃ (hne : L ≠ []), L.head hne ∈ S ∧ L.getLast hne ∈ T ∧
      ∀ (k : ℕ) (hk : k + 1 < L.length), edge L[k] L[k + 1]
  have hexlen : ∃ m : ℕ, ∃ L : List α, L.length = m ∧ Valid L := by
    rcases hex with ⟨L, hL⟩; exact ⟨L.length, L, rfl, hL⟩
  let m := Nat.find hexlen
  obtain ⟨L, hLm, hLne, hhead, hlast, hchain⟩ := Nat.find_spec hexlen
  have hminL : ∀ L' : List α, Valid L' → m ≤ L'.length :=
    fun L' hL' => Nat.find_min' hexlen ⟨L', rfl, hL'⟩
  have hno_chord : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      i + 2 ≤ j → ¬ edge L[i] L[j] := by
    intro i j hi hj hij hedge
    let L' := L.take (i + 1) ++ L.drop j
    have htlen : (L.take (i + 1)).length = i + 1 := by simp; omega
    have hL'len : L'.length = i + 1 + (L.length - j) := by simp [L', htlen]
    have hL'ne : L' ≠ [] := by intro h; rw [h] at hL'len; simp at hL'len; omega
    have hL'head : L'.head hL'ne = L.head hLne := by
      rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
      rw [List.getElem_append_left (by omega : 0 < (L.take (i + 1)).length), List.getElem_take]
    have hdrop_ne : L.drop j ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hL'last : L'.getLast hL'ne = L.getLast hLne := by
      rw [List.getLast_append_of_ne_nil _ hdrop_ne, List.getLast_drop hdrop_ne]
    have hL'chain : ∀ (k : ℕ) (hk : k + 1 < L'.length), edge L'[k] L'[k + 1] := by
      intro k hk
      by_cases hk1 : k + 1 < i + 1
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_take, List.getElem_take]
        exact hchain k (by omega)
      · by_cases hk2 : k = i
        · subst hk2
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
              List.getElem_take, List.getElem_drop]
          have hz : k + 1 - min (k + 1) L.length = 0 := by omega
          simpa [hz] using hedge
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
              List.getElem_drop, List.getElem_drop]
          have h1 : j + (k - (L.take (i + 1)).length) = j + k - (i + 1) := by omega
          have h2 : j + (k + 1 - (L.take (i + 1)).length) = (j + k - (i + 1)) + 1 := by omega
          have hc := hchain (j + k - (i + 1)) (by omega)
          convert hc using 1 <;> congr 1
    have hle := hminL L' ⟨hL'ne, hL'head.symm ▸ hhead, hL'last.symm ▸ hlast, hL'chain⟩
    omega
  have hnodupL : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    dsimp at hij
    by_contra hne
    have hne' : i ≠ j := fun h => hne (Fin.ext h)
    suffices hcontra : ∀ (p q : ℕ) (hp : p < L.length) (hq : q < L.length),
        p < q → L[p] = L[q] → False by
      rcases lt_or_gt_of_ne hne' with h | h
      · exact hcontra i j hi hj h hij
      · exact hcontra j i hj hi h hij.symm
    intro p q hp hq hpq hEq
    let L' := L.take p ++ L.drop q
    have htlen : (L.take p).length = p := by simp; omega
    have hL'len : L'.length = p + (L.length - q) := by simp [L', htlen]
    have hL'ne : L' ≠ [] := by intro h; rw [h] at hL'len; simp at hL'len; omega
    have hL'head : L'.head hL'ne = L.head hLne := by
      rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
      by_cases hp0 : p = 0
      · subst hp0
        simp only [L', List.take_zero, List.nil_append, List.getElem_drop, Nat.add_zero]
        exact hEq.symm
      · rw [List.getElem_append_left (by omega : 0 < (L.take p).length), List.getElem_take]
    have hdrop_ne : L.drop q ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hL'last : L'.getLast hL'ne = L.getLast hLne := by
      rw [List.getLast_append_of_ne_nil _ hdrop_ne, List.getLast_drop hdrop_ne]
    have hL'chain : ∀ (k : ℕ) (hk : k + 1 < L'.length), edge L'[k] L'[k + 1] := by
      intro k hk
      by_cases hk1 : k + 1 < p
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_take, List.getElem_take]
        exact hchain k (by omega)
      · by_cases hk2 : k + 1 = p
        · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
              List.getElem_take, List.getElem_drop]
          have hz : k + 1 - (L.take p).length = 0 := by omega
          simp only [hz, Nat.add_zero]
          have hc := hchain k (by omega)
          rw [← hEq]
          convert hc using 1
          congr 1; omega
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
              List.getElem_drop, List.getElem_drop]
          have h1 : q + (k - (L.take p).length) = q + k - p := by omega
          have h2 : q + (k + 1 - (L.take p).length) = (q + k - p) + 1 := by omega
          have hc := hchain (q + k - p) (by omega)
          convert hc using 1 <;> congr 1
    have hle := hminL L' ⟨hL'ne, hL'head.symm ▸ hhead, hL'last.symm ▸ hlast, hL'chain⟩
    omega
  exact ⟨L, hLne, hhead, hlast, hchain, hnodupL, hno_chord⟩

lemma reflTransGen_path {α : Type*} (edge : α → α → Prop) {s t : α}
    (h : Relation.ReflTransGen edge s t) :
    ∃ (L : List α) (hne : L ≠ []), L.head hne = s ∧ L.getLast hne = t ∧
      ∀ (k : ℕ) (hk : k + 1 < L.length), edge L[k] L[k + 1] := by
  induction h with
  | refl =>
    exact ⟨[s], List.cons_ne_nil _ _, rfl, rfl, fun k hk => by simp at hk⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨L, hLne, hh, hl, hc⟩
    refine ⟨L ++ [c], List.append_ne_nil_of_right_ne_nil L (List.cons_ne_nil _ _),
      by rw [List.head_append_of_ne_nil hLne, hh], by simp, ?_⟩
    intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    by_cases h1 : k + 1 < L.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
      exact hc k h1
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hz : k + 1 - L.length = 0 := by omega
      simp only [hz, List.getElem_singleton]
      have hlastL : L[k] = L.getLast hLne := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      rw [hlastL, hl]
      exact hbc

lemma list_telescope_single (L : List (Fin n)) (r : ℕ) (hr : r + 1 ≤ L.length) :
    ((List.finRange r).map (fun k : Fin r => Finsupp.single L[k.val + 1] 1)).sum +
      Finsupp.single L[0] 1 =
    ((List.finRange r).map (fun k : Fin r => Finsupp.single L[k.val] 1)).sum +
      Finsupp.single L[r] 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, List.map_map, List.map_map]
    have hih := ih (by omega)
    calc
      ((List.finRange r).map (fun k : Fin r => Finsupp.single L[k.val + 1] 1)).sum +
        Finsupp.single L[r + 1] 1 + Finsupp.single L[0] 1
        = (((List.finRange r).map (fun k : Fin r => Finsupp.single L[k.val + 1] 1)).sum +
            Finsupp.single L[0] 1) + Finsupp.single L[r + 1] 1 := by abel
      _ = (((List.finRange r).map (fun k : Fin r => Finsupp.single L[k.val] 1)).sum +
            Finsupp.single L[r] 1) + Finsupp.single L[r + 1] 1 := by rw [hih]
      _ = ((List.finRange r).map (fun k : Fin r => Finsupp.single L[k.val] 1)).sum +
            Finsupp.single L[r] 1 + Finsupp.single L[r + 1] 1 := by abel

lemma baseSet_add {ρ₁ ρ₂ : Finset (Fin n) → ℕ} (h1 : IsRankFn ρ₁) (h2 : IsRankFn ρ₂)
    (x : Exponent n) :
    x ∈ BaseSet (fun A => ρ₁ A + ρ₂ A) ↔
      ∃ a ∈ BaseSet ρ₁, ∃ b ∈ BaseSet ρ₂, a + b = x := by
  constructor
  · intro hx
    have hne1 : (baseFinset ρ₁).Nonempty := by
      obtain ⟨a, ha⟩ := baseSet_nonempty h1
      exact ⟨a, mem_baseFinset.mpr ha⟩
    have hne2 : (baseFinset ρ₂).Nonempty := by
      obtain ⟨b, hb⟩ := baseSet_nonempty h2
      exact ⟨b, mem_baseFinset.mpr hb⟩
    obtain ⟨⟨a, b⟩, hab, hmin⟩ :=
      Finset.exists_min_image (baseFinset ρ₁ ×ˢ baseFinset ρ₂)
        (fun p => posDiff (p.1 + p.2) x) (hne1.product hne2)
    have ha : a ∈ BaseSet ρ₁ := mem_baseFinset.mp (Finset.mem_product.mp hab).1
    have hb : b ∈ BaseSet ρ₂ := mem_baseFinset.mp (Finset.mem_product.mp hab).2
    have hsum : expSum (a + b) = expSum x := by
      rw [expSum_add, ha.1, hb.1, hx.1]
    by_cases h0 : posDiff (a + b) x = 0
    · exact ⟨a, ha, b, hb, (posDiff_eq_zero_iff hsum).mp h0⟩
    · exfalso
      classical
      let S : Finset (Fin n) := Finset.univ.filter (fun j => (a + b) j < x j)
      let T : Finset (Fin n) := Finset.univ.filter (fun j => x j < (a + b) j)
      have hSne : S.Nonempty := by
        have hpd : 0 < posDiff x (a + b) := by rw [posDiff_symm hsum.symm]; omega
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hzero : posDiff x (a + b) = 0 := Finset.sum_eq_zero fun j _ => by
          have hj : j ∉ S := by simp [hempty]
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
          omega
        omega
      let edge1 : Fin n → Fin n → Prop := fun p q => 0 < a q ∧ q ∈ depSet ρ₁ a p
      let edge2 : Fin n → Fin n → Prop := fun p q => 0 < b q ∧ q ∈ depSet ρ₂ b p
      let edge : Fin n → Fin n → Prop := fun p q => edge1 p q ∨ edge2 p q
      by_cases hexpath : ∃ L : List (Fin n), ∃ (hne : L ≠ []), L.head hne ∈ S ∧ L.getLast hne ∈ T ∧
          ∀ (k : ℕ) (hk : k + 1 < L.length), edge L[k] L[k + 1]
      · obtain ⟨L, hLne, hhead, hlast, hchain, hnodupL, hno_chord⟩ :=
          shortest_path_props S T edge hexpath
        have hm2 : 2 ≤ L.length := by
          have hpos : 0 < L.length := List.length_pos_iff.mpr hLne
          by_contra hlt2
          have hlen1 : L.length = 1 := by omega
          have heq_hl : L.head hLne = L.getLast hLne := by
            rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]
            congr 1; omega
          have h1s := (Finset.mem_filter.mp hhead).2
          have h2t := (Finset.mem_filter.mp (heq_hl ▸ hlast)).2
          omega
        have hedge1_trans : ∀ p q r, edge1 p q → edge1 q r → edge1 p r := fun p q r h12 h23 =>
          ⟨h23.1, depSet_subset_of_mem h1 ha h12.2 h23.2⟩
        have hedge2_trans : ∀ p q r, edge2 p q → edge2 q r → edge2 p r := fun p q r h12 h23 =>
          ⟨h23.1, depSet_subset_of_mem h2 hb h12.2 h23.2⟩
        let numEdges := L.length - 1
        let idxList : List (Fin numEdges) := List.finRange numEdges
        obtain ⟨isE1, hisE1⟩ : ∃ f : Fin numEdges → Bool,
            ∀ k : Fin numEdges, f k = true ↔ edge1 L[k.val] L[k.val + 1] :=
          ⟨fun k => decide (edge1 L[k.val] L[k.val + 1]), fun k => decide_eq_true_iff⟩
        have hisE1_false : ∀ k : Fin numEdges, isE1 k = false ↔ ¬ edge1 L[k.val] L[k.val + 1] := by
          intro k
          rw [← hisE1 k]
          cases isE1 k <;> simp
        let idx1 : List (Fin numEdges) := idxList.filter (fun k => isE1 k)
        let idx2 : List (Fin numEdges) := idxList.filter (fun k => !isE1 k)
        let E1 : List (Fin n × Fin n) := idx1.map (fun k => (L[k.val], L[k.val + 1]))
        let E2 : List (Fin n × Fin n) := idx2.map (fun k => (L[k.val], L[k.val + 1]))
        have hinc_filter : ∀ (P : Fin numEdges → Bool),
            (idxList.filter P).Pairwise (fun x y => x.val < y.val) := by
          intro P
          apply List.Pairwise.filter
          rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          simp [idxList, hij]
        have hgap1 : ∀ k1 k2 : Fin numEdges, k1.val < k2.val →
            isE1 k1 = true → isE1 k2 = true → k1.val + 2 ≤ k2.val := by
          intro k1 k2 hlt he1 he2
          by_contra hbad
          have hEq : k2.val = k1.val + 1 := by omega
          have h1' : edge1 L[k1.val] L[k1.val + 1] := (hisE1 k1).mp he1
          have h2' : edge1 L[k1.val + 1] L[k1.val + 2] := by
            have := (hisE1 k2).mp he2
            simpa [hEq] using this
          exact hno_chord k1.val (k1.val + 2) (by omega) (by omega) le_rfl
            (Or.inl (hedge1_trans _ _ _ h1' h2'))
        have hgap2 : ∀ k1 k2 : Fin numEdges, k1.val < k2.val →
            isE1 k1 = false → isE1 k2 = false → k1.val + 2 ≤ k2.val := by
          intro k1 k2 hlt he1 he2
          by_contra hbad
          have hEq : k2.val = k1.val + 1 := by omega
          have h1' : edge2 L[k1.val] L[k1.val + 1] :=
            (hchain k1.val (by omega)).resolve_left ((hisE1_false k1).mp he1)
          have h2k : edge2 L[k2.val] L[k2.val + 1] :=
            (hchain k2.val (by omega)).resolve_left ((hisE1_false k2).mp he2)
          have h2' : edge2 L[k1.val + 1] L[k1.val + 2] := by
            simpa [hEq] using h2k
          exact hno_chord k1.val (k1.val + 2) (by omega) (by omega) le_rfl
            (Or.inr (hedge2_trans _ _ _ h1' h2'))
        have hinjL : ∀ (p q : ℕ) (hp : p < L.length) (hq : q < L.length),
            L[p] = L[q] → p = q := by
          intro p q hp hq hEq
          have := (List.nodup_iff_injective_getElem.mp hnodupL) (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) hEq
          exact congrArg Fin.val this
        have hnodup_endpoints : ∀ (idxs : List (Fin numEdges)),
            idxs.Pairwise (fun x y => x.val + 2 ≤ y.val) →
            ((idxs.map (fun k => (L[k.val], L[k.val + 1]))).map Prod.fst ++
             (idxs.map (fun k => (L[k.val], L[k.val + 1]))).map Prod.snd).Nodup := by
          intro idxs hpw
          rw [List.map_map, List.map_map, List.nodup_append]
          have hnd_idxs : idxs.Nodup := hpw.imp (fun h => Fin.ne_of_lt (by omega))
          have hnodup_fst : (idxs.map (fun k => L[k.val])).Nodup := by
            rw [List.nodup_map_iff_inj_on hnd_idxs]
            intro x _ y _ hEq
            exact Fin.ext (hinjL x.val y.val (by omega) (by omega) hEq)
          have hnodup_snd : (idxs.map (fun k => L[k.val + 1])).Nodup := by
            rw [List.nodup_map_iff_inj_on hnd_idxs]
            intro x _ y _ hEq
            have := hinjL (x.val + 1) (y.val + 1) (by omega) (by omega) hEq
            exact Fin.ext (by omega)
          refine ⟨hnodup_fst, hnodup_snd, ?_⟩
          intro u hu v hv huv
          rw [List.mem_map] at hu hv
          rcases hu with ⟨kx, hkx, rfl⟩
          rcases hv with ⟨ky, hky, rfl⟩
          have heq_idx := hinjL kx.val (ky.val + 1) (by omega) (by omega) huv
          obtain ⟨ix, hix, hgx⟩ := List.mem_iff_getElem.mp hkx
          obtain ⟨iy, hiy, hgy⟩ := List.mem_iff_getElem.mp hky
          have hpw' := List.pairwise_iff_getElem.mp hpw
          by_cases hcmp : ix < iy
          · have := hpw' ix iy hix hiy hcmp; rw [hgx, hgy] at this; omega
          · by_cases hEq' : ix = iy
            · subst hEq'; rw [hgx] at hgy; subst hgy; omega
            · have := hpw' iy ix hiy hix (by omega); rw [hgx, hgy] at this; omega
        have hpw1 : idx1.Pairwise (fun x y => x.val + 2 ≤ y.val) := by
          have hinc := hinc_filter (fun k => isE1 k)
          rw [List.pairwise_iff_getElem] at hinc ⊢
          intro i j hi hj hij
          have h1m := (List.mem_filter.mp (List.getElem_mem hi)).2
          have h2m := (List.mem_filter.mp (List.getElem_mem hj)).2
          exact hgap1 idx1[i] idx1[j] (hinc i j hi hj hij) h1m h2m
        have hpw2 : idx2.Pairwise (fun x y => x.val + 2 ≤ y.val) := by
          have hinc := hinc_filter (fun k => !isE1 k)
          rw [List.pairwise_iff_getElem] at hinc ⊢
          intro i j hi hj hij
          have h1m := (Bool.not_eq_true' _).mp (List.mem_filter.mp (List.getElem_mem hi)).2
          have h2m := (Bool.not_eq_true' _).mp (List.mem_filter.mp (List.getElem_mem hj)).2
          exact hgap2 idx2[i] idx2[j] (hinc i j hi hj hij) h1m h2m
        obtain ⟨a', ha', ha'_eq⟩ := noChord_swaps_mem_baseSet h1 E1 a ha
          (hnodup_endpoints idx1 hpw1)
          (by
            intro e he
            rw [List.mem_map] at he
            rcases he with ⟨k, hk, rfl⟩
            exact (hisE1 k).mp (List.mem_filter.mp hk).2)
          (by
            intro i j hi hj hij
            simp only [E1, List.length_map] at hi hj
            simp only [E1, List.getElem_map]
            have hgap := (List.pairwise_iff_getElem.mp hpw1) i j hi hj hij
            have hnc := hno_chord idx1[i].val (idx1[j].val + 1) (by omega) (by omega) (by omega)
            intro hdep
            have hj_pos : 0 < a L[idx1[j].val + 1] :=
              ((hisE1 idx1[j]).mp (List.mem_filter.mp (List.getElem_mem hj)).2).1
            exact hnc (Or.inl ⟨hj_pos, hdep⟩))
        obtain ⟨b', hb', hb'_eq⟩ := noChord_swaps_mem_baseSet h2 E2 b hb
          (hnodup_endpoints idx2 hpw2)
          (by
            intro e he
            rw [List.mem_map] at he
            rcases he with ⟨k, hk, rfl⟩
            have hne1 : ¬ edge1 L[k.val] L[k.val + 1] :=
              (hisE1_false k).mp ((Bool.not_eq_true' _).mp (List.mem_filter.mp hk).2)
            exact (hchain k.val (by omega)).resolve_left hne1)
          (by
            intro i j hi hj hij
            simp only [E2, List.length_map] at hi hj
            simp only [E2, List.getElem_map]
            have hgap := (List.pairwise_iff_getElem.mp hpw2) i j hi hj hij
            have hnc := hno_chord idx2[i].val (idx2[j].val + 1) (by omega) (by omega) (by omega)
            intro hdep
            have hj_ne1 : ¬ edge1 L[idx2[j].val] L[idx2[j].val + 1] :=
              (hisE1_false idx2[j]).mp ((Bool.not_eq_true' _).mp (List.mem_filter.mp (List.getElem_mem hj)).2)
            have hj_e2 : edge2 L[idx2[j].val] L[idx2[j].val + 1] :=
              (hchain idx2[j].val (by omega)).resolve_left hj_ne1
            exact hnc (Or.inr ⟨hj_e2.1, hdep⟩))
        have hpart_sum : ∀ (f : Fin numEdges → Exponent n),
            (idx1.map f).sum + (idx2.map f).sum = (idxList.map f).sum := by
          intro f
          suffices ∀ (xs : List (Fin numEdges)),
              ((xs.filter (fun k => isE1 k)).map f).sum +
              ((xs.filter (fun k => !isE1 k)).map f).sum = (xs.map f).sum from this idxList
          intro xs
          induction xs with
          | nil => simp
          | cons y ys ih =>
            cases h : isE1 y
            · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                List.map_cons, List.sum_cons]
              rw [← ih, add_left_comm]
            · simp only [List.filter_cons, h, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
                List.map_cons, List.sum_cons]
              rw [← ih, add_assoc]
        have hsum_all_eq :
            (a' + b') + (idxList.map (fun k => Finsupp.single L[k.val + 1] 1)).sum =
              (a + b) + (idxList.map (fun k => Finsupp.single L[k.val] 1)).sum := by
          have h1s := hpart_sum (fun k => Finsupp.single L[k.val + 1] 1)
          have h2s := hpart_sum (fun k => Finsupp.single L[k.val] 1)
          simp only [E1, E2, List.map_map, Function.comp_def] at ha'_eq hb'_eq
          rw [← h1s, ← h2s, add_add_add_comm, ha'_eq, hb'_eq, add_add_add_comm]
        have htel := list_telescope_single L numEdges (by omega)
        have hfinal : (a' + b') + Finsupp.single (L.getLast hLne) 1 =
            (a + b) + Finsupp.single (L.head hLne) 1 := by
          have hhead_eq : L.head hLne = L[0] := List.head_eq_getElem_zero hLne
          have hlast_eq : L.getLast hLne = L[numEdges] := List.getLast_eq_getElem hLne
          rw [hhead_eq, hlast_eq]
          let mid := (idxList.map (fun k => Finsupp.single L[k.val + 1] 1)).sum
          apply add_right_cancel (b := mid)
          calc
            (a' + b') + Finsupp.single L[numEdges] 1 + mid
              = ((a' + b') + mid) + Finsupp.single L[numEdges] 1 := add_right_comm ..
            _ = ((a + b) + (idxList.map (fun k => Finsupp.single L[k.val] 1)).sum) +
                  Finsupp.single L[numEdges] 1 := by rw [hsum_all_eq]
            _ = (a + b) + ((idxList.map (fun k => Finsupp.single L[k.val] 1)).sum +
                  Finsupp.single L[numEdges] 1) := add_assoc ..
            _ = (a + b) + (mid + Finsupp.single L[0] 1) := by rw [← htel]
            _ = (a + b) + Finsupp.single L[0] 1 + mid := by
                  rw [add_comm mid, ← add_assoc]
        have hlt_head : (a + b) (L.head hLne) < x (L.head hLne) := (Finset.mem_filter.mp hhead).2
        have hgt_last : x (L.getLast hLne) < (a + b) (L.getLast hLne) := (Finset.mem_filter.mp hlast).2
        have hswap_eq : a' + b' = swapVec (a + b) (L.getLast hLne) (L.head hLne) := by
          apply add_right_cancel (b := Finsupp.single (L.getLast hLne) 1)
          rw [hfinal, swapVec_add_single (a + b) (L.getLast hLne) (L.head hLne) (by omega)]
        have hpd := posDiff_swapVec_left hgt_last hlt_head
        rw [← hswap_eq] at hpd
        have hle := hmin (a', b') (Finset.mem_product.mpr ⟨mem_baseFinset.mpr ha', mem_baseFinset.mpr hb'⟩)
        dsimp at hle
        omega
      · let R : Finset (Fin n) :=
          Finset.univ.filter (fun k => ∃ s ∈ S, Relation.ReflTransGen edge s k)
        have hSR : S ⊆ R := fun s hs =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ s, s, hs, Relation.ReflTransGen.refl⟩
        have hRT : Disjoint R T := by
          rw [Finset.disjoint_left]
          intro k hkR hkT
          rcases (Finset.mem_filter.mp hkR).2 with ⟨s, hsS, hreach⟩
          rcases reflTransGen_path edge hreach with ⟨L, hLne, hh, hl, hc⟩
          exact hexpath ⟨L, hLne, hh.symm ▸ hsS, hl.symm ▸ hkT, hc⟩
        have hR_closed : ∀ p ∈ R, ∀ q, edge p q → q ∈ R := by
          intro p hpR q hpq
          rcases (Finset.mem_filter.mp hpR).2 with ⟨s, hsS, hsp⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, s, hsS, Relation.ReflTransGen.tail hsp hpq⟩
        have haR : subsetSum a R = ρ₁ R := by
          let D := R.biUnion (depSet ρ₁ a)
          have hD_tight : IsTight ρ₁ a D := isTight_biUnion h1 ha R _ (fun p _ => isTight_depSet h1 ha p)
          have hRD : R ⊆ D := fun p hp => Finset.mem_biUnion.mpr ⟨p, hp, self_mem_depSet ρ₁ a p⟩
          have ha_eq : subsetSum a R = subsetSum a D := by
            apply Finset.sum_subset hRD
            intro q hqD hqR
            rcases Finset.mem_biUnion.mp hqD with ⟨p, hpR, hqp⟩
            by_contra hne0
            exact hqR (hR_closed p hpR q (Or.inl ⟨Nat.pos_of_ne_zero hne0, hqp⟩))
          have h1le := ha.2 R
          have h2le := h1.mono hRD
          unfold IsTight at hD_tight
          omega
        have hbR : subsetSum b R = ρ₂ R := by
          let D := R.biUnion (depSet ρ₂ b)
          have hD_tight : IsTight ρ₂ b D := isTight_biUnion h2 hb R _ (fun p _ => isTight_depSet h2 hb p)
          have hRD : R ⊆ D := fun p hp => Finset.mem_biUnion.mpr ⟨p, hp, self_mem_depSet ρ₂ b p⟩
          have hb_eq : subsetSum b R = subsetSum b D := by
            apply Finset.sum_subset hRD
            intro q hqD hqR
            rcases Finset.mem_biUnion.mp hqD with ⟨p, hpR, hqp⟩
            by_contra hne0
            exact hqR (hR_closed p hpR q (Or.inr ⟨Nat.pos_of_ne_zero hne0, hqp⟩))
          have h1le := hb.2 R
          have h2le := h2.mono hRD
          unfold IsTight at hD_tight
          omega
        have hlt : subsetSum (a + b) R < subsetSum x R := by
          apply Finset.sum_lt_sum
          · intro j hjR
            have hjT : j ∉ T := Finset.disjoint_left.mp hRT hjR
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjT
            exact hjT
          · obtain ⟨s, hsS⟩ := hSne
            exact ⟨s, hSR hsS, (Finset.mem_filter.mp hsS).2⟩
        have hxR := hx.2 R
        dsimp only at hxR
        rw [subsetSum_add, haR, hbR] at hlt
        omega
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨by rw [expSum_add, ha.1, hb.1], fun A => ?_⟩
    rw [subsetSum_add]
    exact Nat.add_le_add (ha.2 A) (hb.2 A)

lemma powFinset_iff_baseSet {U : Finset (Exponent n)} (hne : U.Nonempty)
    (hU : IsPolymatroidalSet U) (k : ℕ) (x : Exponent n) :
    x ∈ powFinset U k ↔ x ∈ BaseSet (fun A => k * rankFn U A) := by
  have hρ := isRankFn_rankFn hne hU
  induction k generalizing x with
  | zero =>
    simp only [powFinset, Finset.mem_singleton, BaseSet, Set.mem_ofPred_eq, Nat.zero_mul]
    constructor
    · rintro rfl; simp [expSum, subsetSum]
    · rintro ⟨h0, _⟩
      ext v
      have := Finset.single_le_sum (f := fun j => x j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      change x v ≤ expSum x at this
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
  | succ k ih =>
    rw [powFinset, mem_addFinset]
    have hfun : (fun A => (k + 1) * rankFn U A) = (fun A => k * rankFn U A + rankFn U A) := by
      ext A; ring
    rw [hfun, baseSet_add (isRankFn_smul hρ k) hρ]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, (ih a).mp ha, b, (mem_iff_mem_baseSet_rankFn hne hU b).mp hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, (ih a).mpr ha, b, (mem_iff_mem_baseSet_rankFn hne hU b).mpr hb, rfl⟩

end Section2

section Section3

variable {n : ℕ}

noncomputable def phi (ρ : Finset (Fin n) → ℕ) (i : ℕ) (A : Finset (Fin n)) : ℕ :=
  by classical exact if A = ∅ then 0 else ρ A + min i (A.card - 1)

lemma phi_empty (ρ : Finset (Fin n) → ℕ) (i : ℕ) : phi ρ i ∅ = 0 := by
  classical simp [phi]

lemma phi_nonempty (ρ : Finset (Fin n) → ℕ) (i : ℕ) {A : Finset (Fin n)} (hA : A.Nonempty) :
    phi ρ i A = ρ A + min i (A.card - 1) := by
  classical simp [phi, hA.ne_empty]

lemma phi_mono {ρ : Finset (Fin n) → ℕ} (hρ : IsRankFn ρ) (i : ℕ)
    {A B : Finset (Fin n)} (hA : A.Nonempty) (hAB : A ⊆ B) :
    phi ρ i A ≤ phi ρ i B := by
  have hB : B.Nonempty := hA.mono hAB
  rw [phi_nonempty _ _ hA, phi_nonempty _ _ hB]
  have h1 := hρ.mono hAB
  have h2 := Finset.card_le_card hAB
  omega

lemma phi_inter_submod {ρ : Finset (Fin n) → ℕ} (hρ : IsRankFn ρ) (i : ℕ)
    {A B : Finset (Fin n)} (hAB : (A ∩ B).Nonempty) :
    phi ρ i (A ∪ B) + phi ρ i (A ∩ B) ≤ phi ρ i A + phi ρ i B := by
  have hA : A.Nonempty := hAB.mono Finset.inter_subset_left
  have hB : B.Nonempty := hAB.mono Finset.inter_subset_right
  have hU : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
  rw [phi_nonempty _ _ hU, phi_nonempty _ _ hAB, phi_nonempty _ _ hA, phi_nonempty _ _ hB]
  have hsub := hρ.submod A B
  have hcard := Finset.card_union_add_card_inter A B
  have hc1 : 1 ≤ (A ∩ B).card := Finset.card_pos.mpr hAB
  have hcA : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
  have hcB : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  omega

def IsPartition (Pt : Finset (Finset (Fin n))) (A : Finset (Fin n)) : Prop :=
  (∀ P ∈ Pt, P.Nonempty) ∧ (Pt : Set (Finset (Fin n))).PairwiseDisjoint id ∧ Pt.biUnion id = A

noncomputable def partFinset (A : Finset (Fin n)) : Finset (Finset (Finset (Fin n))) :=
  by classical exact A.powerset.powerset.filter (fun Pt => IsPartition Pt A)

lemma mem_partFinset {Pt : Finset (Finset (Fin n))} {A : Finset (Fin n)} :
    Pt ∈ partFinset A ↔ IsPartition Pt A := by
  classical
  simp only [partFinset, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · exact And.right
  · intro hP
    refine ⟨?_, hP⟩
    intro P hPmem
    rw [Finset.mem_powerset, ← hP.2.2]
    exact Finset.subset_biUnion_of_mem id hPmem

lemma isPartition_empty : IsPartition (∅ : Finset (Finset (Fin n))) ∅ := by
  refine ⟨by simp, by simp, by simp⟩

lemma isPartition_singleton {A : Finset (Fin n)} (hA : A.Nonempty) :
    IsPartition {A} A := by
  refine ⟨by simpa, by simp, by simp⟩

lemma partFinset_nonempty (A : Finset (Fin n)) : (partFinset A).Nonempty := by
  by_cases hA : A.Nonempty
  · exact ⟨{A}, mem_partFinset.mpr (isPartition_singleton hA)⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA
    exact ⟨∅, mem_partFinset.mpr isPartition_empty⟩

noncomputable def hatPhi (ρ : Finset (Fin n) → ℕ) (i : ℕ) (A : Finset (Fin n)) : ℕ :=
  (partFinset A).inf' (partFinset_nonempty A) (fun Pt => ∑ P ∈ Pt, phi ρ i P)

lemma hatPhi_le_of_isPartition (ρ : Finset (Fin n) → ℕ) (i : ℕ)
    {Pt : Finset (Finset (Fin n))} {A : Finset (Fin n)} (hP : IsPartition Pt A) :
    hatPhi ρ i A ≤ ∑ P ∈ Pt, phi ρ i P :=
  Finset.inf'_le (fun Pt => ∑ P ∈ Pt, phi ρ i P) (mem_partFinset.mpr hP)

lemma exists_isPartition_eq_hatPhi (ρ : Finset (Fin n) → ℕ) (i : ℕ) (A : Finset (Fin n)) :
    ∃ Pt : Finset (Finset (Fin n)), IsPartition Pt A ∧ ∑ P ∈ Pt, phi ρ i P = hatPhi ρ i A := by
  obtain ⟨Pt, hPtmem, hmin⟩ :=
    Finset.exists_min_image (partFinset A) (fun Pt => ∑ P ∈ Pt, phi ρ i P) (partFinset_nonempty A)
  refine ⟨Pt, mem_partFinset.mp hPtmem, le_antisymm ?_ (hatPhi_le_of_isPartition ρ i (mem_partFinset.mp hPtmem))⟩
  exact Finset.le_inf' (partFinset_nonempty A) _ fun Pt' hPt' => hmin Pt' hPt'

lemma hatPhi_empty (ρ : Finset (Fin n) → ℕ) (i : ℕ) : hatPhi ρ i ∅ = 0 := by
  apply le_antisymm _ (Nat.zero_le _)
  have h := hatPhi_le_of_isPartition ρ i isPartition_empty
  simpa using h

lemma hatPhi_le_phi (ρ : Finset (Fin n) → ℕ) (i : ℕ) {A : Finset (Fin n)} (hA : A.Nonempty) :
    hatPhi ρ i A ≤ phi ρ i A := by
  have h := hatPhi_le_of_isPartition ρ i (isPartition_singleton hA)
  simpa using h

lemma hatPhi_mono {ρ : Finset (Fin n) → ℕ} (hρ : IsRankFn ρ) (i : ℕ)
    {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    hatPhi ρ i A ≤ hatPhi ρ i B := by
  classical
  obtain ⟨Pt, hPt, hPteq⟩ := exists_isPartition_eq_hatPhi ρ i B
  let Pt1 := Pt.filter (fun P => (P ∩ A).Nonempty)
  let Pt' := Pt1.image (fun P => P ∩ A)
  have hinj : Set.InjOn (fun P => P ∩ A) (Pt1 : Set (Finset (Fin n))) := by
    intro P hP Q hQ hEq
    dsimp only at hEq
    by_contra hne
    have hdisj := hPt.2.1 (Finset.mem_filter.mp hP).1 (Finset.mem_filter.mp hQ).1 hne
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hP).2
    have hxQ : x ∈ Q ∩ A := hEq ▸ hx
    exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hxQ).1
  have hP' : IsPartition Pt' A := by
    refine ⟨?_, ?_, ?_⟩
    · intro Q hQ
      rcases Finset.mem_image.mp hQ with ⟨P, hP, rfl⟩
      exact (Finset.mem_filter.mp hP).2
    · intro Q1 hQ1 Q2 hQ2 hne
      rcases Finset.mem_image.mp hQ1 with ⟨P1, hP1, rfl⟩
      rcases Finset.mem_image.mp hQ2 with ⟨P2, hP2, rfl⟩
      have hneP : P1 ≠ P2 := fun h => hne (h ▸ rfl)
      have hdisj := hPt.2.1 (Finset.mem_filter.mp hP1).1 (Finset.mem_filter.mp hP2).1 hneP
      exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisj
    · ext x
      simp only [Pt', Pt1, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, id_eq]
      constructor
      · rintro ⟨Q, ⟨P, ⟨_, _⟩, rfl⟩, hx⟩
        exact (Finset.mem_inter.mp hx).2
      · intro hxA
        have hxB : x ∈ B := hAB hxA
        rw [← hPt.2.2] at hxB
        rcases Finset.mem_biUnion.mp hxB with ⟨P, hP, hxP⟩
        exact ⟨P ∩ A, ⟨P, ⟨hP, ⟨x, Finset.mem_inter.mpr ⟨hxP, hxA⟩⟩⟩, rfl⟩,
          Finset.mem_inter.mpr ⟨hxP, hxA⟩⟩
  calc
    hatPhi ρ i A ≤ ∑ Q ∈ Pt', phi ρ i Q := hatPhi_le_of_isPartition ρ i hP'
    _ = ∑ P ∈ Pt1, phi ρ i (P ∩ A) := Finset.sum_image hinj
    _ ≤ ∑ P ∈ Pt1, phi ρ i P := Finset.sum_le_sum fun P hP =>
        phi_mono hρ i (Finset.mem_filter.mp hP).2 Finset.inter_subset_left
    _ ≤ ∑ P ∈ Pt, phi ρ i P := Finset.sum_le_sum_of_subset (Finset.filter_subset _ Pt)
    _ = hatPhi ρ i B := hPteq

lemma list_map_sum_eq_fin_sum {α : Type*} (L : List α) (f : α → ℕ) :
    (L.map f).sum = ∑ k : Fin L.length, f L[k.val] := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]

lemma laminar_uncross {ρ : Finset (Fin n) → ℕ} (hρ : IsRankFn ρ) (i : ℕ)
    (L : List (Finset (Fin n))) (hne : ∀ S ∈ L, S.Nonempty) :
    ∃ L' : List (Finset (Fin n)),
      (∀ S ∈ L', S.Nonempty) ∧
      (∀ v : Fin n, (L'.map (fun S => if v ∈ S then 1 else 0)).sum =
        (L.map (fun S => if v ∈ S then 1 else 0)).sum) ∧
      (L'.map (phi ρ i)).sum ≤ (L.map (phi ρ i)).sum ∧
      (∀ (p q : ℕ) (hp : p < L'.length) (hq : q < L'.length),
        (L'[p] ∩ L'[q]).Nonempty → L'[p] ⊆ L'[q] ∨ L'[q] ⊆ L'[p]) := by
  classical
  let sqPot : List (Finset (Fin n)) → ℕ := fun M => (M.map (fun S => S.card * S.card)).sum
  have hbound : ∀ M : List (Finset (Fin n)), sqPot M ≤ M.length * (n * n) := by
    intro M
    induction M with
    | nil => simp [sqPot]
    | cons S Ms ih =>
      dsimp only [sqPot] at ih ⊢
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hcard : S.card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ S
      have hsq : S.card * S.card ≤ n * n := Nat.mul_le_mul hcard hcard
      omega
  have hstrong : ∀ D : ℕ, ∀ M : List (Finset (Fin n)),
      (∀ S ∈ M, S.Nonempty) → M.length * (n * n) - sqPot M = D →
      ∃ L' : List (Finset (Fin n)),
        (∀ S ∈ L', S.Nonempty) ∧
        (∀ v : Fin n, (L'.map (fun S => if v ∈ S then 1 else 0)).sum =
          (M.map (fun S => if v ∈ S then 1 else 0)).sum) ∧
        (L'.map (phi ρ i)).sum ≤ (M.map (phi ρ i)).sum ∧
        (∀ (p q : ℕ) (hp : p < L'.length) (hq : q < L'.length),
          (L'[p] ∩ L'[q]).Nonempty → L'[p] ⊆ L'[q] ∨ L'[q] ⊆ L'[p]) := by
    intro D
    induction D using Nat.strong_induction_on with
    | h D ih =>
      intro M hMne hD
      by_cases hlam : ∀ (p q : ℕ) (hp : p < M.length) (hq : q < M.length),
          (M[p] ∩ M[q]).Nonempty → M[p] ⊆ M[q] ∨ M[q] ⊆ M[p]
      · exact ⟨M, hMne, fun _ => rfl, le_rfl, hlam⟩
      · push Not at hlam
        rcases hlam with ⟨p, q, hp, hq, hinter, hnot1, hnot2⟩
        have hpq : p ≠ q := by intro h; subst h; exact hnot1 subset_rfl
        let X := M[p]
        let Y := M[q]
        let M1 := (M.set p (X ∪ Y)).set q (X ∩ Y)
        have hlen1 : M1.length = M.length := by simp [M1]
        have hget1 : ∀ (k : ℕ) (hk : k < M.length),
            M1[k]'(by omega) = if k = q then X ∩ Y else if k = p then X ∪ Y else M[k] := by
          intro k hk
          by_cases hkq : k = q
          · subst hkq; simp [M1]
          · by_cases hkp : k = p
            · subst hkp
              have hqp : q ≠ k := hpq.symm
              simp [M1, hkq, hqp]
            · simp [M1, hkq, hkp, Ne.symm hkq, Ne.symm hkp]
        have hM1ne : ∀ S ∈ M1, S.Nonempty := by
          intro S hS
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hS
          have hk' : k < M.length := by omega
          rw [hget1 k hk']
          split_ifs
          · exact hinter
          · exact hinter.mono (Finset.inter_subset_left.trans Finset.subset_union_left)
          · exact hMne M[k] (List.getElem_mem hk')
        -- Compare sums over M1 and M for any g : Finset (Fin n) → ℕ
        have hsum_cmp : ∀ (g : Finset (Fin n) → ℕ),
            (M1.map g).sum + (g X + g Y) = (M.map g).sum + (g (X ∪ Y) + g (X ∩ Y)) := by
          intro g
          rw [list_map_sum_eq_fin_sum, list_map_sum_eq_fin_sum]
          have hfin_eq : ∑ k : Fin M1.length, g M1[k.val] =
              ∑ k : Fin M.length, g (M1[k.val]'(by omega)) := by
            refine Fintype.sum_equiv (finCongr hlen1) _ _ fun k => by simp
          rw [hfin_eq]
          let p' : Fin M.length := ⟨p, hp⟩
          let q' : Fin M.length := ⟨q, hq⟩
          have hp'q' : p' ≠ q' := fun h => hpq (congrArg Fin.val h)
          let rest : Finset (Fin M.length) := Finset.univ \ {p', q'}
          have hsplit : ∀ f : Fin M.length → ℕ,
              ∑ k : Fin M.length, f k = f p' + f q' + ∑ k ∈ rest, f k := by
            intro f
            have h1 : ({p', q'} : Finset (Fin M.length)) ⊆ Finset.univ := Finset.subset_univ _
            have h2 := Finset.sum_sdiff h1 (f := f)
            rw [Finset.sum_pair hp'q'] at h2
            change ∑ k ∈ rest, f k + (f p' + f q') = ∑ k : Fin M.length, f k at h2
            omega
          rw [hsplit (fun k => g (M1[k.val]'(by omega))), hsplit (fun k => g M[k.val])]
          have hrest : ∑ k ∈ rest, g (M1[k.val]'(by omega)) = ∑ k ∈ rest, g M[k.val] := by
            apply Finset.sum_congr rfl
            intro k hk
            simp only [rest, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
              Finset.mem_singleton, true_and, not_or] at hk
            have hkp : k.val ≠ p := fun h => hk.1 (Fin.ext h)
            have hkq : k.val ≠ q := fun h => hk.2 (Fin.ext h)
            rw [hget1 k.val k.isLt]
            simp [hkq, hkp]
          rw [hrest]
          have hgp : M1[p'.val]'(by omega) = X ∪ Y := by
            rw [hget1 p hp]; simp [hpq]
          have hgq : M1[q'.val]'(by omega) = X ∩ Y := by
            rw [hget1 q hq]; simp
          rw [hgp, hgq]
          change g (X ∪ Y) + g (X ∩ Y) + ∑ k ∈ rest, g M[k.val] + (g X + g Y) =
            g X + g Y + ∑ k ∈ rest, g M[k.val] + (g (X ∪ Y) + g (X ∩ Y))
          omega
        have hcov : ∀ v : Fin n,
            (M1.map (fun S => if v ∈ S then 1 else 0)).sum =
            (M.map (fun S => if v ∈ S then 1 else 0)).sum := by
          intro v
          have hc := hsum_cmp (fun S => if v ∈ S then 1 else 0)
          by_cases hvX : v ∈ X <;> by_cases hvY : v ∈ Y <;>
            simp [hvX, hvY] at hc <;> omega
        have hphi : (M1.map (phi ρ i)).sum ≤ (M.map (phi ρ i)).sum := by
          have hc := hsum_cmp (phi ρ i)
          dsimp only [X, Y] at hc
          have hsub := phi_inter_submod hρ i hinter
          omega
        have hsq : sqPot M < sqPot M1 := by
          have hc := hsum_cmp (fun S => S.card * S.card)
          have hcard := Finset.card_union_add_card_inter X Y
          have hcX : (X ∩ Y).card < X.card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.inter_subset_left, fun h => hnot1 ?_⟩
            show X ⊆ Y
            rw [← h]; exact Finset.inter_subset_right
          have hcY : (X ∩ Y).card < Y.card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.inter_subset_right, fun h => hnot2 ?_⟩
            show Y ⊆ X
            rw [← h]; exact Finset.inter_subset_left
          have hmul : X.card * X.card + Y.card * Y.card <
              (X ∪ Y).card * (X ∪ Y).card + (X ∩ Y).card * (X ∩ Y).card := by
            nlinarith
          change sqPot M1 + (X.card * X.card + Y.card * Y.card) =
            sqPot M + ((X ∪ Y).card * (X ∪ Y).card + (X ∩ Y).card * (X ∩ Y).card) at hc
          omega
        have hbm := hbound M1
        have hDlt : M1.length * (n * n) - sqPot M1 < D := by rw [hlen1] at hbm ⊢; omega
        obtain ⟨L', hL'ne, hL'cov, hL'phi, hL'lam⟩ := ih _ hDlt M1 hM1ne rfl
        exact ⟨L', hL'ne, fun v => (hL'cov v).trans (hcov v), hL'phi.trans hphi, hL'lam⟩
  exact hstrong _ L hne rfl

lemma hatPhi_submod {ρ : Finset (Fin n) → ℕ} (hρ : IsRankFn ρ) (i : ℕ)
    (A B : Finset (Fin n)) :
    hatPhi ρ i (A ∪ B) + hatPhi ρ i (A ∩ B) ≤ hatPhi ρ i A + hatPhi ρ i B := by
  classical
  obtain ⟨PtA, hPtA, hPtAeq⟩ := exists_isPartition_eq_hatPhi ρ i A
  obtain ⟨PtB, hPtB, hPtBeq⟩ := exists_isPartition_eq_hatPhi ρ i B
  let L0 := PtA.toList ++ PtB.toList
  have hL0ne : ∀ S ∈ L0, S.Nonempty := by
    intro S hS
    rcases List.mem_append.mp hS with h | h
    · exact hPtA.1 S (Finset.mem_toList.mp h)
    · exact hPtB.1 S (Finset.mem_toList.mp h)
  have htoList_sum : ∀ (S : Finset (Finset (Fin n))) (f : Finset (Fin n) → ℕ),
      (S.toList.map f).sum = ∑ P ∈ S, f P := by
    intro S f
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  have hpart_mult : ∀ (Pt : Finset (Finset (Fin n))) (X : Finset (Fin n)),
      IsPartition Pt X → ∀ v : Fin n,
      (Pt.toList.map (fun S => if v ∈ S then 1 else 0)).sum = if v ∈ X then 1 else 0 := by
    intro Pt X hP v
    rw [htoList_sum]
    by_cases hv : v ∈ X
    · rw [if_pos hv]
      rw [← hP.2.2] at hv
      rcases Finset.mem_biUnion.mp hv with ⟨S0, hS0, hvS0⟩
      simp only [id_eq] at hvS0
      rw [Finset.sum_eq_single S0]
      · simp [hvS0]
      · intro S hS hne
        have hdisj := hP.2.1 hS hS0 hne
        have hvS : v ∉ S := Finset.disjoint_left.mp hdisj |> fun h => fun hv' => h hv' hvS0
        simp [hvS]
      · intro h; exact (h hS0).elim
    · rw [if_neg hv]
      apply Finset.sum_eq_zero
      intro S hS
      have hvS : v ∉ S := fun hv' => hv (hP.2.2 ▸ Finset.mem_biUnion.mpr ⟨S, hS, hv'⟩)
      simp [hvS]
  have hL0cov : ∀ v : Fin n,
      (L0.map (fun S => if v ∈ S then 1 else 0)).sum =
      (if v ∈ A then 1 else 0) + (if v ∈ B then 1 else 0) := by
    intro v
    simp only [L0, List.map_append, List.sum_append]
    rw [hpart_mult PtA A hPtA v, hpart_mult PtB B hPtB v]
  have hL0phi : (L0.map (phi ρ i)).sum = hatPhi ρ i A + hatPhi ρ i B := by
    simp only [L0, List.map_append, List.sum_append]
    rw [htoList_sum PtA (phi ρ i), htoList_sum PtB (phi ρ i), hPtAeq, hPtBeq]
  obtain ⟨L, hLne, hLcov, hLphi, hLlam⟩ := laminar_uncross hρ i L0 hL0ne
  let m := L.length
  let I2 : Finset (Fin m) := Finset.univ.filter (fun k : Fin m =>
    ∃ j : Fin m, j ≠ k ∧ (L[k.val] ⊂ L[j.val] ∨ (L[k.val] = L[j.val] ∧ j.val < k.val)))
  let I1 : Finset (Fin m) := I2ᶜ
  -- Disjointness on I1
  have hI1_disj : ∀ k1 ∈ I1, ∀ k2 ∈ I1, k1 ≠ k2 → Disjoint L[k1.val] L[k2.val] := by
    intro k1 hk1 k2 hk2 hne
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hinter_ne
    have hinter : (L[k1.val] ∩ L[k2.val]).Nonempty := Finset.nonempty_iff_ne_empty.mpr hinter_ne
    have hk1' : k1 ∉ I2 := Finset.mem_compl.mp hk1
    have hk2' : k2 ∉ I2 := Finset.mem_compl.mp hk2
    rcases hLlam k1.val k2.val k1.isLt k2.isLt hinter with h12 | h21
    · by_cases hEq : L[k1.val] = L[k2.val]
      · have hval : k1.val ≠ k2.val := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hval with hlt | hgt
        · exact hk2' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k1, hne, Or.inr ⟨hEq.symm, hlt⟩⟩)
        · exact hk1' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k2, hne.symm, Or.inr ⟨hEq, hgt⟩⟩)
      · exact hk1' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k2, hne.symm,
          Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨h12, hEq⟩)⟩)
    · by_cases hEq : L[k2.val] = L[k1.val]
      · have hval : k1.val ≠ k2.val := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hval with hlt | hgt
        · exact hk2' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k1, hne, Or.inr ⟨hEq, hlt⟩⟩)
        · exact hk1' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k2, hne.symm, Or.inr ⟨hEq.symm, hgt⟩⟩)
      · exact hk2' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k1, hne,
          Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨h21, hEq⟩)⟩)
  have hI1_inj : Set.InjOn (fun k : Fin m => L[k.val]) (I1 : Set (Fin m)) := by
    intro k1 hk1 k2 hk2 hEq
    dsimp only at hEq
    by_contra hne
    have hdisj := hI1_disj k1 hk1 k2 hk2 hne
    obtain ⟨v, hv⟩ := hLne L[k1.val] (List.getElem_mem k1.isLt)
    exact Finset.disjoint_left.mp hdisj hv (hEq ▸ hv)
  have hcov_fin : ∀ v : Fin n,
      ∑ k : Fin m, (if v ∈ L[k.val] then 1 else 0) =
      (if v ∈ A then 1 else 0) + (if v ∈ B then 1 else 0) := by
    intro v
    dsimp only [m]
    rw [← list_map_sum_eq_fin_sum L (fun S => if v ∈ S then 1 else 0), hLcov v, hL0cov v]
  let Pt1 : Finset (Finset (Fin n)) := I1.image (fun k : Fin m => L[k.val])
  have hPt1 : IsPartition Pt1 (A ∪ B) := by
    refine ⟨?_, ?_, ?_⟩
    · intro P hP
      rcases Finset.mem_image.mp hP with ⟨k, _, rfl⟩
      exact hLne L[k.val] (List.getElem_mem k.isLt)
    · intro P1 hP1 P2 hP2 hne
      rcases Finset.mem_image.mp hP1 with ⟨k1, hk1, rfl⟩
      rcases Finset.mem_image.mp hP2 with ⟨k2, hk2, rfl⟩
      exact hI1_disj k1 hk1 k2 hk2 (fun h => hne (h ▸ rfl))
    · ext v
      simp only [Pt1, Finset.mem_biUnion, Finset.mem_image, id_eq]
      constructor
      · rintro ⟨P, ⟨k, _, rfl⟩, hv⟩
        have hpos : 1 ≤ ∑ j : Fin m, (if v ∈ L[j.val] then 1 else 0) := by
          have := Finset.single_le_sum (f := fun j : Fin m => if v ∈ L[j.val] then 1 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
          simp only [hv, ↓reduceIte] at this
          exact this
        rw [hcov_fin v] at hpos
        by_cases hvA : v ∈ A
        · exact Finset.mem_union_left B hvA
        · by_cases hvB : v ∈ B
          · exact Finset.mem_union_right A hvB
          · simp [hvA, hvB] at hpos
      · intro hvAB
        let Kv : Finset (Fin m) := Finset.univ.filter (fun k : Fin m => v ∈ L[k.val])
        have hKvne : Kv.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have h0 : ∑ k : Fin m, (if v ∈ L[k.val] then 1 else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro k _
            have hk : k ∉ Kv := by simp [hempty]
            simp only [Kv, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            simp [hk]
          rw [hcov_fin v] at h0
          rcases Finset.mem_union.mp hvAB with hvA | hvB
          · simp [hvA] at h0
          · simp [hvB] at h0
        let score : Fin m → ℕ := fun k => L[k.val].card * (m + 1) + (m - k.val)
        obtain ⟨k0, hk0, hmax⟩ := Finset.exists_max_image Kv score hKvne
        have hvk0 : v ∈ L[k0.val] := (Finset.mem_filter.mp hk0).2
        have hk0I1 : k0 ∈ I1 := by
          rw [Finset.mem_compl]
          intro hk0I2
          rcases (Finset.mem_filter.mp hk0I2).2 with ⟨j, hjk, hlt | ⟨hEq, hjlt⟩⟩
          · have hvj : v ∈ L[j.val] := hlt.subset hvk0
            have hjKv : j ∈ Kv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩
            have hsc := hmax j hjKv
            have hcardlt : L[k0.val].card < L[j.val].card := Finset.card_lt_card hlt
            have hk0lt : k0.val < m := k0.isLt
            have hjlt' : j.val < m := j.isLt
            dsimp only [score] at hsc
            have hmul : (L[k0.val].card + 1) * (m + 1) ≤ L[j.val].card * (m + 1) :=
              Nat.mul_le_mul_right (m + 1) hcardlt
            have hmul2 : L[k0.val].card * (m + 1) + (m + 1) ≤ L[j.val].card * (m + 1) := by
              linarith
            omega
          · have hvj : v ∈ L[j.val] := hEq ▸ hvk0
            have hjKv : j ∈ Kv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩
            have hsc := hmax j hjKv
            have hk0lt : k0.val < m := k0.isLt
            dsimp only [score] at hsc
            rw [hEq] at hsc
            omega
        exact ⟨L[k0.val], ⟨k0, hk0I1, rfl⟩, hvk0⟩
  -- Cover count on I1 and I2
  have hI1_cov : ∀ v : Fin n,
      ∑ k ∈ I1, (if v ∈ L[k.val] then 1 else 0) = if v ∈ A ∪ B then 1 else 0 := by
    intro v
    by_cases hv : v ∈ A ∪ B
    · rw [if_pos hv]
      rw [← hPt1.2.2] at hv
      rcases Finset.mem_biUnion.mp hv with ⟨P, hP, hvP⟩
      simp only [id_eq] at hvP
      rcases Finset.mem_image.mp hP with ⟨k0, hk0, rfl⟩
      rw [Finset.sum_eq_single k0]
      · simp [hvP]
      · intro k hk hne
        have hdisj := hI1_disj k hk k0 hk0 hne
        have hvk : v ∉ L[k.val] := fun hv' => Finset.disjoint_left.mp hdisj hv' hvP
        simp [hvk]
      · intro h; exact (h hk0).elim
    · rw [if_neg hv]
      apply Finset.sum_eq_zero
      intro k hk
      have hvk : v ∉ L[k.val] := fun hv' =>
        hv (hPt1.2.2 ▸ Finset.mem_biUnion.mpr ⟨L[k.val], Finset.mem_image_of_mem _ hk, hv'⟩)
      simp [hvk]
  have hI2_cov : ∀ v : Fin n,
      ∑ k ∈ I2, (if v ∈ L[k.val] then 1 else 0) = if v ∈ A ∩ B then 1 else 0 := by
    intro v
    have hsplit : ∑ k ∈ I2, (if v ∈ L[k.val] then 1 else 0) +
        ∑ k ∈ I1, (if v ∈ L[k.val] then 1 else 0) =
        ∑ k : Fin m, (if v ∈ L[k.val] then 1 else 0) :=
      Finset.sum_add_sum_compl I2 (fun k : Fin m => if v ∈ L[k.val] then 1 else 0)
    rw [hI1_cov v, hcov_fin v] at hsplit
    by_cases hvA : v ∈ A <;> by_cases hvB : v ∈ B <;> simp [hvA, hvB] at hsplit ⊢ <;> omega
  have hI2_disj : ∀ k1 ∈ I2, ∀ k2 ∈ I2, k1 ≠ k2 → Disjoint L[k1.val] L[k2.val] := by
    intro k1 hk1 k2 hk2 hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hsub : ({k1, k2} : Finset (Fin m)) ⊆ I2 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin m => if v ∈ L[k.val] then 1 else 0) hsub
    rw [Finset.sum_pair hne, hI2_cov v] at hle
    simp only [hv1, hv2, ↓reduceIte] at hle
    split_ifs at hle <;> omega
  have hI2_inj : Set.InjOn (fun k : Fin m => L[k.val]) (I2 : Set (Fin m)) := by
    intro k1 hk1 k2 hk2 hEq
    dsimp only at hEq
    by_contra hne
    have hdisj := hI2_disj k1 hk1 k2 hk2 hne
    obtain ⟨v, hv⟩ := hLne L[k1.val] (List.getElem_mem k1.isLt)
    exact Finset.disjoint_left.mp hdisj hv (hEq ▸ hv)
  let Pt2 : Finset (Finset (Fin n)) := I2.image (fun k : Fin m => L[k.val])
  have hPt2 : IsPartition Pt2 (A ∩ B) := by
    refine ⟨?_, ?_, ?_⟩
    · intro P hP
      rcases Finset.mem_image.mp hP with ⟨k, _, rfl⟩
      exact hLne L[k.val] (List.getElem_mem k.isLt)
    · intro P1 hP1 P2 hP2 hne
      rcases Finset.mem_image.mp hP1 with ⟨k1, hk1, rfl⟩
      rcases Finset.mem_image.mp hP2 with ⟨k2, hk2, rfl⟩
      exact hI2_disj k1 hk1 k2 hk2 (fun h => hne (h ▸ rfl))
    · ext v
      simp only [Pt2, Finset.mem_biUnion, Finset.mem_image, id_eq]
      constructor
      · rintro ⟨P, ⟨k, hk, rfl⟩, hv⟩
        have hle := Finset.single_le_sum (f := fun j : Fin m => if v ∈ L[j.val] then 1 else 0)
          (fun _ _ => Nat.zero_le _) hk
        rw [hI2_cov v] at hle
        simp only [hv, ↓reduceIte] at hle
        by_contra hnot
        simp [hnot] at hle
      · intro hv
        have h1 : ∑ k ∈ I2, (if v ∈ L[k.val] then 1 else 0) = 1 := by
          rw [hI2_cov v, if_pos hv]
        by_contra hnone
        push Not at hnone
        have h0 : ∑ k ∈ I2, (if v ∈ L[k.val] then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hvk : v ∉ L[k.val] := hnone L[k.val] ⟨k, hk, rfl⟩
            simp [hvk]
        omega
  calc
    hatPhi ρ i (A ∪ B) + hatPhi ρ i (A ∩ B)
      ≤ ∑ P ∈ Pt1, phi ρ i P + ∑ P ∈ Pt2, phi ρ i P :=
          Nat.add_le_add (hatPhi_le_of_isPartition ρ i hPt1) (hatPhi_le_of_isPartition ρ i hPt2)
    _ = ∑ k ∈ I1, phi ρ i L[k.val] + ∑ k ∈ I2, phi ρ i L[k.val] := by
          rw [Finset.sum_image hI1_inj, Finset.sum_image hI2_inj]
    _ = ∑ k : Fin m, phi ρ i L[k.val] := by
          rw [add_comm]
          exact Finset.sum_add_sum_compl I2 (fun k : Fin m => phi ρ i L[k.val])
    _ = (L.map (phi ρ i)).sum := (list_map_sum_eq_fin_sum L (phi ρ i)).symm
    _ ≤ (L0.map (phi ρ i)).sum := hLphi
    _ = hatPhi ρ i A + hatPhi ρ i B := hL0phi

lemma isRankFn_hatPhi {ρ : Finset (Fin n) → ℕ} (hρ : IsRankFn ρ) (i : ℕ) :
    IsRankFn (hatPhi ρ i) where
  zero := hatPhi_empty ρ i
  mono := fun h => hatPhi_mono hρ i h
  submod := fun A B => hatPhi_submod hρ i A B

lemma rankFn_le_sum_of_isPartition {ρ : Finset (Fin n) → ℕ} (hρ : IsRankFn ρ)
    {Pt : Finset (Finset (Fin n))} {A : Finset (Fin n)} (hP : IsPartition Pt A) :
    ρ A ≤ ∑ P ∈ Pt, ρ P := by
  classical
  rw [← hP.2.2]
  clear hP
  induction Pt using Finset.induction_on with
  | empty => simp [hρ.zero]
  | @insert P Pt hPnot ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hPnot]
    simp only [id_eq]
    have hsub := hρ.submod P (Pt.biUnion id)
    omega

lemma hatPhi_univ_le (ρ : Finset (Fin n) → ℕ) (i : ℕ) :
    hatPhi ρ i Finset.univ ≤ ρ Finset.univ + i := by
  by_cases hne : (Finset.univ : Finset (Fin n)).Nonempty
  · have h1 := hatPhi_le_phi ρ i hne
    rw [phi_nonempty ρ i hne] at h1
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, hatPhi_empty]
    omega

lemma forall_le_hatPhi_iff (ρ : Finset (Fin n) → ℕ) (i : ℕ) (a : Exponent n) :
    (∀ A : Finset (Fin n), subsetSum a A ≤ hatPhi ρ i A) ↔
    (∀ A : Finset (Fin n), A.Nonempty → subsetSum a A ≤ phi ρ i A) := by
  constructor
  · intro h A hA
    exact (h A).trans (hatPhi_le_phi ρ i hA)
  · intro h A
    obtain ⟨Pt, hPt, hPteq⟩ := exists_isPartition_eq_hatPhi ρ i A
    rw [← hPteq]
    have haA : subsetSum a A = ∑ P ∈ Pt, subsetSum a P := by
      rw [← hPt.2.2, subsetSum, Finset.sum_biUnion hPt.2.1]
      rfl
    rw [haA]
    exact Finset.sum_le_sum fun P hP => h P (hPt.1 P hP)

-- CLAIM A: Exact dilation identity for hatPhi!
theorem hatPhi_smul_eq {ρ : Finset (Fin n) → ℕ} (hρ : IsRankFn ρ)
    {i s : ℕ} (his : i ≤ s) (A : Finset (Fin n)) :
    hatPhi (fun B => s * ρ B) i A = (s - i) * ρ A + hatPhi (fun B => i * ρ B) i A := by
  by_cases hA : A.Nonempty
  · apply le_antisymm
    · obtain ⟨Pt, hPt, hPteq⟩ := exists_isPartition_eq_hatPhi (fun B => i * ρ B) i A
      have hsum_ge : ρ A ≤ ∑ P ∈ Pt, ρ P := rankFn_le_sum_of_isPartition hρ hPt
      have hsum_i : ∑ P ∈ Pt, phi (fun B => i * ρ B) i P =
          i * (∑ P ∈ Pt, ρ P) + ∑ P ∈ Pt, min i (P.card - 1) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun P hP => phi_nonempty _ i (hPt.1 P hP)
      by_cases hEq : ∑ P ∈ Pt, ρ P = ρ A
      · have hle := hatPhi_le_of_isPartition (fun B => s * ρ B) i hPt
        have hsum_s : ∑ P ∈ Pt, phi (fun B => s * ρ B) i P =
            s * (∑ P ∈ Pt, ρ P) + ∑ P ∈ Pt, min i (P.card - 1) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun P hP => phi_nonempty _ i (hPt.1 P hP)
        rw [hsum_s, hEq] at hle
        rw [← hPteq, hsum_i, hEq]
        have hs : (s - i) * ρ A + i * ρ A = s * ρ A := by
          rw [← Nat.add_mul, Nat.sub_add_cancel his]
        omega
      · have hge1 : ρ A + 1 ≤ ∑ P ∈ Pt, ρ P := by omega
        have hle := hatPhi_le_phi (fun B => s * ρ B) i hA
        rw [phi_nonempty _ i hA] at hle
        rw [← hPteq, hsum_i]
        have hmul : i * ρ A + i ≤ i * (∑ P ∈ Pt, ρ P) := by
          have := Nat.mul_le_mul_left i hge1
          linarith
        have hmin : min i (A.card - 1) ≤ i := min_le_left _ _
        have hs : (s - i) * ρ A + i * ρ A = s * ρ A := by
          rw [← Nat.add_mul, Nat.sub_add_cancel his]
        omega
    · obtain ⟨Pt, hPt, hPteq⟩ := exists_isPartition_eq_hatPhi (fun B => s * ρ B) i A
      rw [← hPteq]
      have hsum_ge : ρ A ≤ ∑ P ∈ Pt, ρ P := rankFn_le_sum_of_isPartition hρ hPt
      have hle_i := hatPhi_le_of_isPartition (fun B => i * ρ B) i hPt
      have hsum_s : ∑ P ∈ Pt, phi (fun B => s * ρ B) i P =
          s * (∑ P ∈ Pt, ρ P) + ∑ P ∈ Pt, min i (P.card - 1) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun P hP => phi_nonempty _ i (hPt.1 P hP)
      have hsum_i : ∑ P ∈ Pt, phi (fun B => i * ρ B) i P =
          i * (∑ P ∈ Pt, ρ P) + ∑ P ∈ Pt, min i (P.card - 1) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun P hP => phi_nonempty _ i (hPt.1 P hP)
      rw [hsum_s]
      rw [hsum_i] at hle_i
      have hmul : (s - i) * ρ A ≤ (s - i) * (∑ P ∈ Pt, ρ P) := Nat.mul_le_mul_left (s - i) hsum_ge
      have hs : (s - i) * (∑ P ∈ Pt, ρ P) + i * (∑ P ∈ Pt, ρ P) = s * (∑ P ∈ Pt, ρ P) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel his]
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA
    simp [hatPhi_empty, hρ.zero]

end Section3

section Section4

variable {n : ℕ}

noncomputable def MatroidBases (U : Finset (Exponent n)) (a : Exponent n) (i : ℕ) :
    Finset (Support n) :=
  by classical exact Finset.univ.filter (fun S =>
    S.card = i ∧ (∀ j ∈ S, 0 < a j) ∧ a - indVec S ∈ U)

lemma mem_matroidBases {U : Finset (Exponent n)} {a : Exponent n} {i : ℕ} {S : Support n} :
    S ∈ MatroidBases U a i ↔ S.card = i ∧ (∀ j ∈ S, 0 < a j) ∧ a - indVec S ∈ U := by
  classical simp [MatroidBases]

lemma coloopFree_iff_phi_bounds {ρ : Finset (Fin n) → ℕ} (hρ : IsRankFn ρ)
    {i : ℕ} (hi : 0 < i) {a : Exponent n} (hsum : expSum a = ρ Finset.univ + i) :
    ((MatroidBases (baseFinset ρ) a i).Nonempty ∧
      ∀ j : Fin n, ∃ S ∈ MatroidBases (baseFinset ρ) a i, j ∉ S) ↔
    (∀ A : Finset (Fin n), A.Nonempty → subsetSum a A ≤ phi ρ i A) := by
  constructor
  · rintro ⟨⟨S0, hS0⟩, hnoc⟩ A hA
    rw [phi_nonempty ρ i hA]
    have hle_i : subsetSum a A ≤ ρ A + i := by
      rcases mem_matroidBases.mp hS0 with ⟨hcard, hpos, hmem⟩
      rw [mem_baseFinset] at hmem
      have h1 : subsetSum (a - indVec S0) A ≤ ρ A := hmem.2 A
      have hadd : (a - indVec S0) + indVec S0 = a := by
        ext v
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, indVec_apply]
        split_ifs with hv
        · have := hpos v hv; omega
        · omega
      have h2 := congrArg (fun x => subsetSum x A) hadd
      rw [subsetSum_add, subsetSum_indVec] at h2
      have h3 : (A ∩ S0).card ≤ S0.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have hle_card : subsetSum a A ≤ ρ A + (A.card - 1) := by
      obtain ⟨j0, hj0A⟩ := hA
      obtain ⟨S, hS, hj0S⟩ := hnoc j0
      rcases mem_matroidBases.mp hS with ⟨_, hpos, hmem⟩
      rw [mem_baseFinset] at hmem
      have h1 : subsetSum (a - indVec S) A ≤ ρ A := hmem.2 A
      have hadd : (a - indVec S) + indVec S = a := by
        ext v
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, indVec_apply]
        split_ifs with hv
        · have := hpos v hv; omega
        · omega
      have h2 := congrArg (fun x => subsetSum x A) hadd
      rw [subsetSum_add, subsetSum_indVec] at h2
      have hsub : A ∩ S ⊆ A.erase j0 := by
        intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hvA, hvS⟩
        exact Finset.mem_erase.mpr ⟨fun h => hj0S (h ▸ hvS), hvA⟩
      have h3 : (A ∩ S).card ≤ (A.erase j0).card := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hj0A] at h3
      omega
    omega
  · intro hphi
    classical
    let E0 : Finset (Fin n) := Finset.univ.filter (fun j => 0 < a j)
    have haE0 : subsetSum a E0 = expSum a := by
      apply Finset.sum_subset (Finset.subset_univ E0)
      intro j _ hjE0
      simp only [E0, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjE0
      omega
    have hE0ne : E0.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, subsetSum, Finset.sum_empty] at haE0
      omega
    have hE0card : i + 1 ≤ E0.card := by
      have h1 := hphi E0 hE0ne
      rw [phi_nonempty ρ i hE0ne, haE0, hsum] at h1
      have h2 := hρ.mono (Finset.subset_univ E0)
      omega
    have hnoc : ∀ j0 : Fin n, ∃ S ∈ MatroidBases (baseFinset ρ) a i, j0 ∉ S := by
      intro j0
      let E := E0.erase j0
      have hEcard : i ≤ E.card := by
        dsimp only [E]
        by_cases hj0 : j0 ∈ E0
        · rw [Finset.card_erase_of_mem hj0]; omega
        · rw [Finset.erase_eq_of_notMem hj0]; omega
      let τ : Finset (Fin n) → ℕ := fun A => min i (A ∩ E).card
      have hτ : IsRankFn τ := by
        refine ⟨by simp [τ], ?_, ?_⟩
        · intro A B hAB
          exact min_le_min_left i (Finset.card_le_card (Finset.inter_subset_inter_right hAB))
        · intro A B
          dsimp only [τ]
          have hunion : (A ∪ B) ∩ E = (A ∩ E) ∪ (B ∩ E) := Finset.union_inter_distrib_right A B E
          have hinter : (A ∩ B) ∩ E = (A ∩ E) ∩ (B ∩ E) := by ext x; simp
          rw [hunion, hinter]
          have hcard := Finset.card_union_add_card_inter (A ∩ E) (B ∩ E)
          have h1 : ((A ∩ E) ∩ (B ∩ E)).card ≤ (A ∩ E).card := Finset.card_le_card Finset.inter_subset_left
          have h2 : ((A ∩ E) ∩ (B ∩ E)).card ≤ (B ∩ E).card := Finset.card_le_card Finset.inter_subset_right
          omega
      have hτ_univ : τ Finset.univ = i := by
        simp only [τ, Finset.univ_inter]
        omega
      have ha_sum : a ∈ BaseSet (fun A => ρ A + τ A) := by
        refine ⟨?_, ?_⟩
        · show expSum a = ρ Finset.univ + τ Finset.univ
          rw [hsum, hτ_univ]
        intro A
        let A' := A ∩ E0
        have haA : subsetSum a A = subsetSum a A' := by
          symm
          apply Finset.sum_subset Finset.inter_subset_left
          intro j hjA hjA'
          have hjE0 : j ∉ E0 := fun h => hjA' (Finset.mem_inter.mpr ⟨hjA, h⟩)
          simp only [E0, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjE0
          omega
        by_cases hA' : A'.Nonempty
        · have h1 := hphi A' hA'
          rw [phi_nonempty ρ i hA'] at h1
          have h2 : ρ A' ≤ ρ A := hρ.mono Finset.inter_subset_left
          have hAE : A' \ {j0} = A ∩ E := by
            ext x
            simp only [A', E, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_singleton,
              Finset.mem_erase]
            tauto
          have h3 : A'.card - 1 ≤ (A ∩ E).card := by
            rw [← hAE]
            have hle := Finset.card_sdiff_add_card_inter A' {j0}
            have hle2 : (A' ∩ {j0}).card ≤ 1 := by
              have := Finset.card_le_card (Finset.inter_subset_right (s₁ := A') (s₂ := {j0}))
              simpa using this
            omega
          dsimp only [τ]
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hA'
          rw [haA, hA', subsetSum, Finset.sum_empty]
          exact Nat.zero_le _
      obtain ⟨u, hu, v, hv, huv⟩ := (baseSet_add hρ hτ a).mp ha_sum
      have hv01 : ∀ j : Fin n, v j ≤ if j ∈ E then 1 else 0 := by
        intro j
        have h1 := hv.2 {j}
        simp only [subsetSum, Finset.sum_singleton, τ] at h1
        by_cases hjE : j ∈ E
        · have : ({j} ∩ E).card = 1 := by simp [hjE]
          rw [this] at h1; simp [hjE]; omega
        · have : ({j} ∩ E).card = 0 := by simp [hjE]
          rw [this] at h1; simp [hjE]; omega
      let S : Support n := Finset.univ.filter (fun j => v j = 1)
      have hSE : S ⊆ E := by
        intro j hj
        have hv1 : v j = 1 := (Finset.mem_filter.mp hj).2
        have hle := hv01 j
        by_contra hnot
        simp [hnot] at hle; omega
      have hv_eq : v = indVec S := by
        ext j
        rw [indVec_apply]
        have hle := hv01 j
        by_cases hjS : j ∈ S
        · rw [if_pos hjS]; exact (Finset.mem_filter.mp hjS).2
        · rw [if_neg hjS]
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hjS
          split_ifs at hle <;> omega
      have hScard : S.card = i := by
        rw [← expSum_indVec S, ← hv_eq, hv.1, hτ_univ]
      have hSpos : ∀ j ∈ S, 0 < a j := fun j hj =>
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hSE hj))).2
      have hj0S : j0 ∉ S := fun h => (Finset.mem_erase.mp (hSE h)).1 rfl
      have hsub_eq : a - indVec S = u := by
        ext j
        have := congrArg (fun f => f j) huv
        rw [hv_eq] at this
        simp only [Finsupp.tsub_apply, Finsupp.add_apply] at this ⊢
        omega
      refine ⟨S, mem_matroidBases.mpr ⟨hScard, hSpos, ?_⟩, hj0S⟩
      rw [hsub_eq, mem_baseFinset]
      exact hu
    obtain ⟨j0, _⟩ := hE0ne
    obtain ⟨S0, hS0, _⟩ := hnoc j0
    exact ⟨⟨S0, hS0⟩, hnoc⟩

lemma coloopFree_iff_mem_baseSet_hatPhi {ρ : Finset (Fin n) → ℕ} (hρ : IsRankFn ρ)
    {i : ℕ} (hi : 0 < i) (a : Exponent n) :
    (expSum a = ρ Finset.univ + i ∧
      (MatroidBases (baseFinset ρ) a i).Nonempty ∧
      ∀ j : Fin n, ∃ S ∈ MatroidBases (baseFinset ρ) a i, j ∉ S) ↔
    (hatPhi ρ i Finset.univ = ρ Finset.univ + i ∧ a ∈ BaseSet (hatPhi ρ i)) := by
  constructor
  · rintro ⟨hsum, hne, hnoc⟩
    have hphi := (coloopFree_iff_phi_bounds hρ hi hsum).mp ⟨hne, hnoc⟩
    have hhat := (forall_le_hatPhi_iff ρ i a).mpr hphi
    have hle := hatPhi_univ_le ρ i
    have hge : ρ Finset.univ + i ≤ hatPhi ρ i Finset.univ := by
      have := hhat Finset.univ
      change expSum a ≤ hatPhi ρ i Finset.univ at this
      omega
    have heq : hatPhi ρ i Finset.univ = ρ Finset.univ + i := le_antisymm hle hge
    exact ⟨heq, by rw [BaseSet, Set.mem_ofPred_eq]; exact ⟨hsum.trans heq.symm, hhat⟩⟩
  · rintro ⟨heq, ha⟩
    have hsum : expSum a = ρ Finset.univ + i := ha.1.trans heq
    have hphi : ∀ A : Finset (Fin n), A.Nonempty → subsetSum a A ≤ phi ρ i A :=
      (forall_le_hatPhi_iff ρ i a).mp ha.2
    obtain ⟨hne, hnoc⟩ := (coloopFree_iff_phi_bounds hρ hi hsum).mpr hphi
    exact ⟨hsum, hne, hnoc⟩

end Section4

section Section5

variable {n : ℕ} {K : Type} [Field K]

lemma boundary_zero (S : Support n) : boundary (0 : Support n → K) S = 0 := by
  simp [boundary]

lemma boundary_add (z1 z2 : Support n → K) (S : Support n) :
    boundary (fun T => z1 T + z2 T) S = boundary z1 S + boundary z2 S := by
  simp only [boundary, mul_add, Finset.sum_add_distrib]

lemma boundary_sub (z1 z2 : Support n → K) (S : Support n) :
    boundary (fun T => z1 T - z2 T) S = boundary z1 S - boundary z2 S := by
  simp only [boundary, mul_sub, Finset.sum_sub_distrib]

lemma boundary_boundary (z : Support n → K) (S : Support n) :
    boundary (boundary z) S = 0 := by
  classical
  let f : Fin n × Fin n → K := fun p =>
    (-1 : K) ^ (S.filter (fun v => v < p.1)).card *
      ((-1 : K) ^ ((insert p.1 S).filter (fun v => v < p.2)).card *
        z (insert p.2 (insert p.1 S)))
  let P : Finset (Fin n × Fin n) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 ∉ S ∧ p.2 ∉ S ∧ p.1 ≠ p.2)
  have hrew : boundary (boundary z) S = ∑ p ∈ P, f p := by
    simp only [boundary, Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro ⟨j, k⟩ hjk
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, not_or] at hjk
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and]
      exact ⟨hjk.1, hjk.2.2, Ne.symm hjk.2.1⟩
    · intro ⟨j1, k1⟩ _ ⟨j2, k2⟩ _ hEq
      simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      rfl
    · intro ⟨j, k⟩ hjk
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and] at hjk
      refine ⟨⟨j, k⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, not_or]
      exact ⟨hjk.1, Ne.symm hjk.2.2, hjk.2.1⟩
    · intro ⟨j, k⟩ _
      rfl
  rw [hrew]
  let Plt := P.filter (fun p => p.1 < p.2)
  let Pgt := P.filter (fun p => p.2 < p.1)
  have hdisj : Disjoint Plt Pgt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    exact lt_asymm h1 h2
  have hunion : Plt ∪ Pgt = P := by
    ext ⟨j, k⟩
    simp only [Plt, Pgt, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hne : j ≠ k := (Finset.mem_filter.mp h).2.2.2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hgt⟩
  rw [← hunion, Finset.sum_union hdisj]
  have hswap_sum : ∑ p ∈ Pgt, f p = ∑ p ∈ Plt, f (p.2, p.1) := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro ⟨j, k⟩ hjk
      simp only [Pgt, Plt, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_self, true_and] at hjk ⊢
      exact ⟨⟨hjk.1.2.1, hjk.1.1, hjk.1.2.2.symm⟩, hjk.2⟩
    · intro ⟨j1, k1⟩ _ ⟨j2, k2⟩ _ hEq
      simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      rfl
    · intro ⟨j, k⟩ hjk
      simp only [Pgt, Plt, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_self, true_and] at hjk ⊢
      exact ⟨(k, j), ⟨⟨hjk.1.2.1, hjk.1.1, hjk.1.2.2.symm⟩, hjk.2⟩, rfl⟩
    · intro ⟨j, k⟩ _; rfl
  rw [hswap_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro ⟨j, k⟩ hjk
  simp only [Plt, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    and_self, true_and] at hjk
  rcases hjk with ⟨⟨hjS, hkS, _⟩, hlt⟩
  have h1 : ((insert j S).filter (fun v => v < k)).card = (S.filter (fun v => v < k)).card + 1 := by
    have hEq : (insert j S).filter (fun v => v < k) = insert j (S.filter (fun v => v < k)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hvS, hvk⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hvS, hvk⟩
      · rintro (rfl | ⟨hvS, hvk⟩)
        · exact ⟨Or.inl rfl, hlt⟩
        · exact ⟨Or.inr hvS, hvk⟩
    rw [hEq, Finset.card_insert_of_notMem (fun h => hjS (Finset.mem_filter.mp h).1)]
  have h2 : ((insert k S).filter (fun v => v < j)).card = (S.filter (fun v => v < j)).card := by
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hvS, hvj⟩
      · exact (lt_asymm hlt hvj).elim
      · exact ⟨hvS, hvj⟩
    · rintro ⟨hvS, hvj⟩
      exact ⟨Or.inr hvS, hvj⟩
  have hins : insert k (insert j S) = insert j (insert k S) := Finset.insert_comm k j S
  dsimp only [f]
  rw [h1, h2, hins, pow_succ]
  ring

lemma isKoszulChain_zero (J : Ideal (MvPolynomial (Fin n) K)) (a : Exponent n) (i : ℕ) :
    IsKoszulChain J a i (0 : Support n → K) := by
  intro S h; exact (h rfl).elim

lemma isKoszulChain_add {J : Ideal (MvPolynomial (Fin n) K)} {a : Exponent n} {i : ℕ}
    {z1 z2 : Support n → K} (h1 : IsKoszulChain J a i z1) (h2 : IsKoszulChain J a i z2) :
    IsKoszulChain J a i (fun S => z1 S + z2 S) := by
  intro S hne
  by_cases hz1 : z1 S = 0
  · simp only [hz1, zero_add] at hne
    exact h2 S hne
  · exact h1 S hz1

lemma isKoszulChain_sub {J : Ideal (MvPolynomial (Fin n) K)} {a : Exponent n} {i : ℕ}
    {z1 z2 : Support n → K} (h1 : IsKoszulChain J a i z1) (h2 : IsKoszulChain J a i z2) :
    IsKoszulChain J a i (fun S => z1 S - z2 S) := by
  intro S hne
  by_cases hz1 : z1 S = 0
  · simp only [hz1, zero_sub, neg_ne_zero] at hne
    exact h2 S hne
  · exact h1 S hz1

lemma isKoszulChain_mono {J1 J2 : Ideal (MvPolynomial (Fin n) K)} (hJ : J1 ≤ J2)
    {a : Exponent n} {i : ℕ} {z : Support n → K} (hz : IsKoszulChain J1 a i z) :
    IsKoszulChain J2 a i z := by
  intro S hne
  obtain ⟨hcard, hpos, hmem⟩ := hz S hne
  exact ⟨hcard, hpos, hJ hmem⟩

lemma koszulFace_subset {J : Ideal (MvPolynomial (Fin n) K)} {a : Exponent n}
    {R S : Support n} (hRS : R ⊆ S) (hS : KoszulFace J a S) :
    KoszulFace J a R := by
  rcases hS with ⟨hpos, hmem⟩
  refine ⟨fun j hj => hpos j (hRS hj), ?_⟩
  have hdiff : (a - indVec S) + indVec (S \ R) = a - indVec R := by
    ext v
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, indVec_apply, Finset.mem_sdiff]
    by_cases hvS : v ∈ S
    · have hvpos := hpos v hvS
      by_cases hvR : v ∈ R
      · simp [hvS, hvR]
      · simp [hvS, hvR]; omega
    · have hvR : v ∉ R := fun h => hvS (hRS h)
      simp [hvS, hvR]
  have hmul : MvPolynomial.monomial (indVec (S \ R)) (1 : K) *
      MvPolynomial.monomial (a - indVec S) (1 : K) =
      MvPolynomial.monomial (a - indVec R) (1 : K) := by
    rw [MvPolynomial.monomial_mul, one_mul, add_comm, hdiff]
  change MvPolynomial.monomial (a - indVec R) (1 : K) ∈ J
  rw [← hmul]
  exact Ideal.mul_mem_left J _ hmem

lemma isKoszulChain_boundary {J : Ideal (MvPolynomial (Fin n) K)} {a : Exponent n} {i : ℕ}
    {w : Support n → K} (hw : IsKoszulChain J a (i + 1) w) :
    IsKoszulChain J a i (boundary w) := by
  intro S hne
  unfold boundary at hne
  have hex : ∃ j ∈ Finset.univ.filter (fun j => j ∉ S),
      (-1 : K) ^ (S.filter (fun v => v < j)).card * w (insert j S) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Finset.sum_eq_zero hall)
  rcases hex with ⟨j, hjf, hjne⟩
  have hjS : j ∉ S := (Finset.mem_filter.mp hjf).2
  have hwne : w (insert j S) ≠ 0 := right_ne_zero_of_mul hjne
  obtain ⟨hcard, hface⟩ := hw (insert j S) hwne
  rw [Finset.card_insert_of_notMem hjS] at hcard
  exact ⟨by omega, koszulFace_subset (Finset.subset_insert j S) hface⟩

lemma not_hasKoszulHomology_bot (a : Exponent n) (i : ℕ) :
    ¬ HasKoszulHomology (⊥ : Ideal (MvPolynomial (Fin n) K)) a i := by
  rintro ⟨z, hz, _, hnot⟩
  apply hnot
  refine ⟨0, isKoszulChain_zero ⊥ a (i + 1), fun S => ?_⟩
  rw [boundary_zero]
  by_contra hne
  have hne' : z S ≠ 0 := Ne.symm hne
  obtain ⟨_, _, hmem⟩ := hz S hne'
  rw [Ideal.mem_bot] at hmem
  have h1 : MvPolynomial.coeff (a - ∑ j ∈ S, Finsupp.single j 1)
      (MvPolynomial.monomial (a - ∑ j ∈ S, Finsupp.single j 1) (1 : K)) = 1 := by
    simp [MvPolynomial.coeff_monomial]
  rw [hmem, MvPolynomial.coeff_zero] at h1
  exact zero_ne_one h1

lemma shiftIdeal_bot (i : ℕ) :
    shiftIdeal (⊥ : Ideal (MvPolynomial (Fin n) K)) i = ⊥ := by
  rw [shiftIdeal]
  have hset : {f : MvPolynomial (Fin n) K |
      ∃ a : Exponent n, HasKoszulHomology (⊥ : Ideal (MvPolynomial (Fin n) K)) a i ∧
        f = MvPolynomial.monomial a (1 : K)} = ∅ := by
    ext f
    simp [not_hasKoszulHomology_bot]
  rw [hset, Ideal.span_empty]

lemma not_hasKoszulHomology_of_lt_deg {U : Finset (Exponent n)} {d : ℕ}
    (hd : ∀ u ∈ U, expSum u = d) {a : Exponent n} {i : ℕ} (hlt : expSum a < d + i) :
    ¬ HasKoszulHomology (generatedIdeal K U) a i := by
  rintro ⟨z, hz, _, hnot⟩
  apply hnot
  refine ⟨0, isKoszulChain_zero _ a (i + 1), fun S => ?_⟩
  rw [boundary_zero]
  by_contra hne
  obtain ⟨hcard, hface⟩ := hz S (Ne.symm hne)
  obtain ⟨u, huU, hle⟩ := (KoszulFace_generatedIdeal_iff U a S).mp hface
  have hsum_le : expSum (u + indVec S) ≤ expSum a := Finset.sum_le_sum fun j _ => hle j
  rw [expSum_add, hd u huU, expSum_indVec, hcard] at hsum_le
  omega

lemma chain_succ_eq_zero_of_eq_deg {U : Finset (Exponent n)} {d : ℕ}
    (hd : ∀ u ∈ U, expSum u = d) {a : Exponent n} {i : ℕ} (heq : expSum a = d + i)
    {w : Support n → K} (hw : IsKoszulChain (generatedIdeal K U) a (i + 1) w) :
    ∀ S, w S = 0 := by
  intro S
  by_contra hne
  obtain ⟨hcard, hface⟩ := hw S hne
  obtain ⟨u, huU, hle⟩ := (KoszulFace_generatedIdeal_iff U a S).mp hface
  have hsum_le : expSum (u + indVec S) ≤ expSum a := Finset.sum_le_sum fun j _ => hle j
  rw [expSum_add, hd u huU, expSum_indVec, hcard] at hsum_le
  omega

lemma koszulFace_eq_deg_iff_mem_matroidBases {U : Finset (Exponent n)} {d : ℕ}
    (hd : ∀ u ∈ U, expSum u = d) {a : Exponent n} {i : ℕ} (heq : expSum a = d + i)
    (S : Support n) :
    (S.card = i ∧ KoszulFace (generatedIdeal K U) a S) ↔ S ∈ MatroidBases U a i := by
  rw [mem_matroidBases, KoszulFace_generatedIdeal_iff]
  constructor
  · rintro ⟨hcard, u, huU, hle⟩
    have hsum_eq : expSum (u + indVec S) = expSum a := by
      rw [expSum_add, hd u huU, expSum_indVec, hcard, heq]
    have hEq := eq_of_le_of_expSum_eq hle hsum_eq
    obtain ⟨hpos, _⟩ := le_sub_indVec_iff.mpr hle
    have hsub : a - indVec S = u := by
      ext v
      have := congrArg (fun f => f v) hEq
      simp only [Finsupp.tsub_apply, Finsupp.add_apply] at this ⊢
      omega
    exact ⟨hcard, hpos, hsub.symm ▸ huU⟩
  · rintro ⟨hcard, hpos, hmem⟩
    refine ⟨hcard, a - indVec S, hmem, ?_⟩
    exact le_sub_indVec_iff.mp ⟨hpos, le_rfl⟩

lemma coloop_kills_homology {U : Finset (Exponent n)} {d : ℕ}
    (hd : ∀ u ∈ U, expSum u = d) {a : Exponent n} {i : ℕ} (heq : expSum a = d + i)
    (hH : HasKoszulHomology (generatedIdeal K U) a i) :
    (MatroidBases U a i).Nonempty ∧ ∀ p : Fin n, ∃ S ∈ MatroidBases U a i, p ∉ S := by
  rcases hH with ⟨z, hz, hcyc, hnot⟩
  have hzne : ∃ S0, z S0 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnot ⟨0, isKoszulChain_zero _ a (i + 1), fun S => by rw [boundary_zero, hall S]⟩
  rcases hzne with ⟨S0, hS0ne⟩
  have hS0mem : S0 ∈ MatroidBases U a i :=
    (koszulFace_eq_deg_iff_mem_matroidBases hd heq S0).mp (hz S0 hS0ne)
  refine ⟨⟨S0, hS0mem⟩, ?_⟩
  intro p
  by_contra hcoloop
  push Not at hcoloop
  have hall0 : ∀ S, z S = 0 := by
    intro S
    by_cases hSmem : S ∈ MatroidBases U a i
    · have hpS : p ∈ S := hcoloop S hSmem
      let R := S.erase p
      have h0 := hcyc R
      unfold boundary at h0
      have hpR : p ∉ R := Finset.notMem_erase p S
      have hins : insert p R = S := Finset.insert_erase hpS
      rw [Finset.sum_eq_single p] at h0
      · rw [hins] at h0
        have hsign : (-1 : K) ^ (R.filter (fun v => v < p)).card ≠ 0 := pow_ne_zero _ (by simp)
        exact (mul_eq_zero.mp h0).resolve_left hsign
      · intro j hjf hjp
        have hnotB : insert j R ∉ MatroidBases U a i := fun hB => by
          have hp_in := hcoloop (insert j R) hB
          rcases Finset.mem_insert.mp hp_in with hEq | hR
          · exact hjp hEq.symm
          · exact hpR hR
        have hz0 : z (insert j R) = 0 := by
          by_contra hne
          exact hnotB ((koszulFace_eq_deg_iff_mem_matroidBases hd heq (insert j R)).mp (hz _ hne))
        simp [hz0]
      · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpR⟩)).elim
    · by_contra hne
      exact hSmem ((koszulFace_eq_deg_iff_mem_matroidBases hd heq S).mp (hz S hne))
  exact hS0ne (hall0 S0)

-- Colex order on Exponent n
def colexLt (u v : Exponent n) : Prop :=
  ∃ q : Fin n, u q < v q ∧ ∀ r : Fin n, q < r → u r = v r

def colexLe (u v : Exponent n) : Prop := u = v ∨ colexLt u v

lemma colexLt_irrefl (u : Exponent n) : ¬ colexLt u u := by
  rintro ⟨q, hlt, _⟩; exact lt_irrefl _ hlt

lemma colexLt_trans {u v w : Exponent n} (h1 : colexLt u v) (h2 : colexLt v w) :
    colexLt u w := by
  rcases h1 with ⟨q1, hlt1, heq1⟩
  rcases h2 with ⟨q2, hlt2, heq2⟩
  rcases lt_trichotomy q1 q2 with hlt | rfl | hgt
  · refine ⟨q2, ?_, fun r hr => (heq1 r (hlt.trans hr)).trans (heq2 r hr)⟩
    rw [heq1 q2 hlt]; exact hlt2
  · exact ⟨q1, hlt1.trans hlt2, fun r hr => (heq1 r hr).trans (heq2 r hr)⟩
  · refine ⟨q1, ?_, fun r hr => (heq1 r hr).trans (heq2 r (hgt.trans hr))⟩
    rw [← heq2 q1 hgt]; exact hlt1

lemma colexLt_trichotomy (u v : Exponent n) : colexLt u v ∨ u = v ∨ colexLt v u := by
  by_cases hEq : u = v
  · exact Or.inr (Or.inl hEq)
  · classical
    let D : Finset (Fin n) := Finset.univ.filter (fun j => u j ≠ v j)
    have hDne : D.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hEq
      ext j
      by_contra hne
      have : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      simp [hempty] at this
    let q := D.max' hDne
    have hqD : q ∈ D := Finset.max'_mem D hDne
    have hqne : u q ≠ v q := (Finset.mem_filter.mp hqD).2
    have habove : ∀ r : Fin n, q < r → u r = v r := by
      intro r hr
      by_contra hne
      have hrD : r ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩
      have hle : r ≤ q := Finset.le_max' D r hrD
      exact not_lt_of_ge hle hr
    rcases lt_or_gt_of_ne hqne with hlt | hgt
    · exact Or.inl ⟨q, hlt, habove⟩
    · exact Or.inr (Or.inr ⟨q, hgt, fun r hr => (habove r hr).symm⟩)

lemma colexLe_refl (u : Exponent n) : colexLe u u := Or.inl rfl

lemma colexLe_trans {u v w : Exponent n} (h1 : colexLe u v) (h2 : colexLe v w) :
    colexLe u w := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (colexLt_trans h1 h2)

lemma colexLe_antisymm {u v : Exponent n} (h1 : colexLe u v) (h2 : colexLe v u) : u = v := by
  rcases h1 with rfl | h1
  · rfl
  · rcases h2 with rfl | h2
    · rfl
    · exact (colexLt_irrefl u (colexLt_trans h1 h2)).elim

lemma colexLe_total (u v : Exponent n) : colexLe u v ∨ colexLe v u := by
  rcases colexLt_trichotomy u v with h | rfl | h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr (Or.inr h)

lemma swapVec_colexLt {u : Exponent n} {p q : Fin n} (hpq : p < q) (huq : 0 < u q) :
    colexLt (swapVec u q p) u := by
  refine ⟨q, ?_, ?_⟩
  · rw [swapVec_apply]
    have hpq' : p ≠ q := ne_of_lt hpq
    simp only [↓reduceIte, hpq']
    omega
  · intro r hr
    rw [swapVec_apply]
    have hqr : q ≠ r := ne_of_lt hr
    have hpr : p ≠ r := ne_of_lt (hpq.trans hr)
    simp [hqr, hpr]

noncomputable def insertColex (x : Exponent n) : List (Exponent n) → List (Exponent n)
  | [] => [x]
  | y :: ys => by classical exact if colexLe x y then x :: y :: ys else y :: insertColex x ys

lemma mem_insertColex (x : Exponent n) (L : List (Exponent n)) (z : Exponent n) :
    z ∈ insertColex x L ↔ z = x ∨ z ∈ L := by
  induction L with
  | nil => simp [insertColex]
  | cons y ys ih =>
    classical
    simp only [insertColex]
    split_ifs
    · simp only [List.mem_cons]
    · simp only [List.mem_cons, ih]; tauto

lemma nodup_insertColex {x : Exponent n} {L : List (Exponent n)}
    (hx : x ∉ L) (hnd : L.Nodup) : (insertColex x L).Nodup := by
  induction L with
  | nil => simp [insertColex]
  | cons y ys ih =>
    classical
    simp only [List.mem_cons, not_or] at hx
    simp only [List.nodup_cons] at hnd
    simp only [insertColex]
    split_ifs
    · simp only [List.nodup_cons, List.mem_cons, not_or]
      exact ⟨hx, hnd⟩
    · simp only [List.nodup_cons, mem_insertColex, not_or]
      exact ⟨⟨Ne.symm hx.1, hnd.1⟩, ih hx.2 hnd.2⟩

lemma pairwise_insertColex {x : Exponent n} {L : List (Exponent n)}
    (hx : x ∉ L) (hpw : L.Pairwise colexLt) : (insertColex x L).Pairwise colexLt := by
  induction L with
  | nil => simp [insertColex]
  | cons y ys ih =>
    classical
    simp only [List.mem_cons, not_or] at hx
    simp only [List.pairwise_cons] at hpw
    simp only [insertColex]
    split_ifs with hle
    · have hxy : colexLt x y := by
        rcases hle with rfl | hlt
        · exact (hx.1 rfl).elim
        · exact hlt
      simp only [List.pairwise_cons, List.mem_cons]
      refine ⟨?_, hpw.1, hpw.2⟩
      rintro z (rfl | hz)
      · exact hxy
      · exact colexLt_trans hxy (hpw.1 z hz)
    · have hyx : colexLt y x := by
        rcases colexLt_trichotomy x y with h | h | h
        · exact (hle (Or.inr h)).elim
        · exact (hle (Or.inl h)).elim
        · exact h
      simp only [List.pairwise_cons, mem_insertColex]
      refine ⟨?_, ih hx.2 hpw.2⟩
      rintro z (rfl | hz)
      · exact hyx
      · exact hpw.1 z hz

noncomputable def sortListColex : List (Exponent n) → List (Exponent n)
  | [] => []
  | x :: xs => insertColex x (sortListColex xs)

lemma mem_sortListColex (L : List (Exponent n)) (z : Exponent n) :
    z ∈ sortListColex L ↔ z ∈ L := by
  induction L with
  | nil => simp [sortListColex]
  | cons x xs ih => simp [sortListColex, mem_insertColex, ih]

lemma nodup_sortListColex {L : List (Exponent n)} (hnd : L.Nodup) :
    (sortListColex L).Nodup := by
  induction L with
  | nil => simp [sortListColex]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    exact nodup_insertColex (fun h => hnd.1 ((mem_sortListColex xs x).mp h)) (ih hnd.2)

lemma pairwise_sortListColex {L : List (Exponent n)} (hnd : L.Nodup) :
    (sortListColex L).Pairwise colexLt := by
  induction L with
  | nil => simp [sortListColex]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    exact pairwise_insertColex (fun h => hnd.1 ((mem_sortListColex xs x).mp h)) (ih hnd.2)

noncomputable def colexList (U : Finset (Exponent n)) : List (Exponent n) :=
  sortListColex U.toList

lemma colexList_mem (U : Finset (Exponent n)) (u : Exponent n) :
    u ∈ colexList U ↔ u ∈ U := by
  rw [colexList, mem_sortListColex, Finset.mem_toList]

lemma colexList_nodup (U : Finset (Exponent n)) : (colexList U).Nodup :=
  nodup_sortListColex (Finset.nodup_toList U)

lemma colexList_pairwise (U : Finset (Exponent n)) :
    (colexList U).Pairwise colexLt :=
  pairwise_sortListColex (Finset.nodup_toList U)

noncomputable def initFinset (L : List (Exponent n)) (k : ℕ) : Finset (Exponent n) :=
  by classical exact (L.take k).toFinset

lemma initFinset_zero (L : List (Exponent n)) : initFinset L 0 = ∅ := by
  classical simp [initFinset]

lemma initFinset_length (U : Finset (Exponent n)) :
    initFinset (colexList U) (colexList U).length = U := by
  classical
  ext u
  simp [initFinset, colexList_mem]

lemma initFinset_succ (L : List (Exponent n)) {k : ℕ} (hk : k < L.length) :
    initFinset L (k + 1) = insert L[k] (initFinset L k) := by
  classical
  ext u
  simp only [initFinset, List.mem_toFinset, Finset.mem_insert, List.take_succ_eq_append_getElem hk,
    List.mem_append, List.mem_singleton]
  tauto

lemma initFinset_subset_succ (L : List (Exponent n)) {k : ℕ} (hk : k < L.length) :
    initFinset L k ⊆ initFinset L (k + 1) := by
  rw [initFinset_succ L hk]
  exact Finset.subset_insert _ _

lemma initFinset_subset_full (U : Finset (Exponent n)) (k : ℕ) :
    initFinset (colexList U) k ⊆ U := by
  classical
  intro u hu
  rw [initFinset, List.mem_toFinset] at hu
  exact (colexList_mem U u).mp (List.mem_of_mem_take hu)

lemma mem_initFinset_iff_colexLt (U : Finset (Exponent n)) {k : ℕ}
    (hk : k < (colexList U).length) {v : Exponent n} (hv : v ∈ U) :
    v ∈ initFinset (colexList U) k ↔ colexLt v (colexList U)[k] := by
  classical
  let L := colexList U
  have hpw := List.pairwise_iff_getElem.mp (colexList_pairwise U)
  change v ∈ initFinset L k ↔ colexLt v L[k]
  rw [initFinset, List.mem_toFinset]
  constructor
  · intro hvtake
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hvtake
    have hjlen : j < k := by
      simp only [List.length_take] at hj; dsimp only [L] at hj; omega
    have hget' : L[j]'(by dsimp only [L]; omega) = v := by
      simpa [List.getElem_take] using hget
    rw [← hget']
    exact hpw j k (by omega) hk hjlen
  · intro hlt
    have hvL : v ∈ L := (colexList_mem U v).mpr hv
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hvL
    have hjk : j < k := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hkj
      · exact colexLt_irrefl _ (hget ▸ hlt)
      · exact colexLt_irrefl _ (colexLt_trans (hget ▸ hlt) (hpw k j hk hj hkj))
    rw [List.mem_iff_getElem]
    refine ⟨j, by simp only [List.length_take]; omega, ?_⟩
    simpa [List.getElem_take] using hget

noncomputable def LQSet (U : Finset (Exponent n)) (u : Exponent n) : Finset (Fin n) :=
  by classical exact Finset.univ.filter (fun p =>
    ∃ q : Fin n, p < q ∧ 0 < u q ∧ swapVec u q p ∈ U)

lemma mem_LQSet {U : Finset (Exponent n)} {u : Exponent n} {p : Fin n} :
    p ∈ LQSet U u ↔ ∃ q : Fin n, p < q ∧ 0 < u q ∧ swapVec u q p ∈ U := by
  classical simp [LQSet]

lemma linear_quotient_iff {U : Finset (Exponent n)} (hU : IsPolymatroidalSet U)
    {k : ℕ} (hk : k < (colexList U).length) (b : Exponent n) :
    (∃ v ∈ initFinset (colexList U) k, v ≤ (colexList U)[k] + b) ↔
    (∃ p ∈ LQSet U (colexList U)[k], 0 < b p) := by
  let L := colexList U
  let u := L[k]
  have huU : u ∈ U := (colexList_mem U u).mp (List.getElem_mem hk)
  change (∃ v ∈ initFinset L k, v ≤ u + b) ↔ (∃ p ∈ LQSet U u, 0 < b p)
  constructor
  · rintro ⟨v, hvinit, hle⟩
    have hvU : v ∈ U := initFinset_subset_full U k hvinit
    have hlt : colexLt v u := (mem_initFinset_iff_colexLt U hk hvU).mp hvinit
    rcases hlt with ⟨q, hvq, habove⟩
    obtain ⟨p, hupvp, hswap⟩ := hU.2 u huU v hvU q hvq
    change swapVec u q p ∈ U at hswap
    have hpq : p < q := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hqp
      · omega
      · have := habove p hqp; omega
    have hbp : 0 < b p := by
      have := hle p
      simp only [Finsupp.add_apply] at this
      omega
    exact ⟨p, mem_LQSet.mpr ⟨q, hpq, by omega, hswap⟩, hbp⟩
  · rintro ⟨p, hpLQ, hbp⟩
    rcases mem_LQSet.mp hpLQ with ⟨q, hpq, huq, hswapU⟩
    refine ⟨swapVec u q p, ?_, ?_⟩
    · exact (mem_initFinset_iff_colexLt U hk hswapU).mpr (swapVec_colexLt hpq huq)
    · intro r
      rw [swapVec_apply, Finsupp.add_apply]
      by_cases hpr : p = r
      · subst hpr; simp; omega
      · simp [hpr]; omega

-- Linear resolution vanishing for initFinset (colexList U) k when d + i < expSum a!
lemma linear_resolution_vanishing {U : Finset (Exponent n)} {d : ℕ}
    (hd : ∀ u ∈ U, expSum u = d) (hU : IsPolymatroidalSet U) :
    ∀ (k : ℕ) (_hk : k ≤ (colexList U).length) (a : Exponent n) (i : ℕ),
      0 < i → d + i < expSum a →
      ∀ z : Support n → K,
        IsKoszulChain (generatedIdeal K (initFinset (colexList U) k)) a i z →
        (∀ S, boundary z S = 0) →
        ∃ w : Support n → K,
          IsKoszulChain (generatedIdeal K (initFinset (colexList U) k)) a (i + 1) w ∧
          ∀ S, boundary w S = z S := by
  intro k
  induction k with
  | zero =>
    intro _ a i _ _ z hz _
    refine ⟨0, isKoszulChain_zero _ a (i + 1), fun S => ?_⟩
    rw [boundary_zero]
    by_contra hne
    obtain ⟨_, hface⟩ := hz S (Ne.symm hne)
    obtain ⟨u, hu, _⟩ := (KoszulFace_generatedIdeal_iff _ a S).mp hface
    rw [initFinset_zero] at hu
    exact (Finset.notMem_empty u hu).elim
  | succ k ih =>
    intro hk a i hi hdeg z hz hcyc
    classical
    let L := colexList U
    have hklt : k < L.length := Nat.lt_of_succ_le hk
    let u := L[k]
    have huU : u ∈ U := (colexList_mem U u).mp (List.getElem_mem hklt)
    let Jk := generatedIdeal K (initFinset L k)
    let Jk1 := generatedIdeal K (initFinset L (k + 1))
    have hJk_le : Jk ≤ Jk1 := by
      apply Ideal.span_mono
      rintro f ⟨v, hv, rfl⟩
      exact ⟨v, initFinset_subset_succ L hklt hv, rfl⟩
    have hface_split : ∀ S : Support n,
        KoszulFace Jk1 a S ↔ KoszulFace Jk a S ∨ u + indVec S ≤ a := by
      intro S
      simp only [Jk1, Jk, u, KoszulFace_generatedIdeal_iff, initFinset_succ L hklt,
        Finset.mem_insert, exists_eq_or_imp]
      exact or_comm
    by_cases hule : u ≤ a
    · let b := a - u
      have hab : u + b = a := by
        ext v; have := hule v; simp only [b, Finsupp.add_apply, Finsupp.tsub_apply]; omega
      let V : Finset (Fin n) := Finset.univ.filter (fun j => 0 < b j)
      let Lset := LQSet U u
      have hu_face_iff : ∀ S : Support n, u + indVec S ≤ a ↔ S ⊆ V := by
        intro S
        constructor
        · intro hle j hj
          have := hle j
          have hv := congrArg (fun f => f j) hab
          simp only [Finsupp.add_apply, indVec_apply, if_pos hj] at this hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
        · intro hSV j
          have hv := congrArg (fun f => f j) hab
          simp only [Finsupp.add_apply, indVec_apply] at hv ⊢
          split_ifs with hj
          · have hbj : 0 < b j := (Finset.mem_filter.mp (hSV hj)).2
            omega
          · omega
      have hJk_on_V : ∀ S : Support n, S ⊆ V →
          (KoszulFace Jk a S ↔ ∃ p ∈ Lset, 0 < (b - indVec S) p) := by
        intro S hSV
        rw [KoszulFace_generatedIdeal_iff]
        have hiff : (∃ v ∈ initFinset L k, v + indVec S ≤ a) ↔
            (∃ v ∈ initFinset L k, v ≤ u + (b - indVec S)) := by
          constructor <;> rintro ⟨v, hv, hle⟩ <;> refine ⟨v, hv, fun j => ?_⟩
          · have hj := hle j
            have habj := congrArg (fun f => f j) hab
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, indVec_apply] at hj habj ⊢
            split_ifs at hj ⊢ with h
            · have hbj : 0 < b j := (Finset.mem_filter.mp (hSV h)).2; omega
            · omega
          · have hj := hle j
            have habj := congrArg (fun f => f j) hab
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, indVec_apply] at hj habj ⊢
            split_ifs at hj ⊢ with h
            · have hbj : 0 < b j := (Finset.mem_filter.mp (hSV h)).2; omega
            · omega
        rw [hiff]
        exact linear_quotient_iff hU hklt (b - indVec S)
      -- Split into Subcase 1a, Subcase 1b, Subcase 1c!
      by_cases hge2 : ∃ p ∈ Lset, 2 ≤ b p
      · rcases hge2 with ⟨p, hpL, hbp2⟩
        have hz_Jk : IsKoszulChain Jk a i z := by
          intro S hne
          obtain ⟨hcard, hface⟩ := hz S hne
          refine ⟨hcard, ?_⟩
          rcases (hface_split S).mp hface with h | huS
          · exact h
          · have hSV : S ⊆ V := (hu_face_iff S).mp huS
            rw [hJk_on_V S hSV]
            refine ⟨p, hpL, ?_⟩
            simp only [Finsupp.tsub_apply, indVec_apply]
            split_ifs <;> omega
        obtain ⟨w, hw, hweq⟩ := ih (Nat.le_of_lt hklt) a i hi hdeg z hz_Jk hcyc
        exact ⟨w, isKoszulChain_mono hJk_le hw, hweq⟩
      · push Not at hge2
        -- Now ∀ p ∈ Lset, b p ≤ 1
        by_cases hcone : ∃ v ∈ V, v ∉ Lset
        · rcases hcone with ⟨v, hvV, hvnotL⟩
          have hJk_on_V' : ∀ S : Support n, S ⊆ V →
              (KoszulFace Jk a S ↔ ¬ (Lset ∩ V ⊆ S)) := by
            intro S hSV
            rw [hJk_on_V S hSV]
            constructor
            · rintro ⟨p, hpL, hpos⟩ hsub
              have hbp1 : b p < 2 := hge2 p hpL
              simp only [Finsupp.tsub_apply, indVec_apply] at hpos
              have hpV : p ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ p, by split_ifs at hpos <;> omega⟩
              have hpS : p ∈ S := hsub (Finset.mem_inter.mpr ⟨hpL, hpV⟩)
              simp only [hpS, ↓reduceIte] at hpos
              omega
            · intro hnot
              rw [Finset.not_subset] at hnot
              rcases hnot with ⟨p, hpLV, hpnotS⟩
              rcases Finset.mem_inter.mp hpLV with ⟨hpL, hpV⟩
              refine ⟨p, hpL, ?_⟩
              have hbp : 0 < b p := (Finset.mem_filter.mp hpV).2
              simp only [Finsupp.tsub_apply, indVec_apply, hpnotS, ↓reduceIte]
              omega
          let w0 : Support n → K := fun T =>
            if T.card = i + 1 ∧ v ∈ T ∧ Lset ∩ V ⊆ T ∧ T ⊆ V then
              (-1 : K) ^ ((T.erase v).filter (fun x => x < v)).card * z (T.erase v)
            else 0
          have hw0_chain : IsKoszulChain Jk1 a (i + 1) w0 := by
            intro T hne
            have hcond : T.card = i + 1 ∧ v ∈ T ∧ Lset ∩ V ⊆ T ∧ T ⊆ V := by
              by_contra h
              simp [w0, h] at hne
            exact ⟨hcond.1, (hface_split T).mpr (Or.inr ((hu_face_iff T).mpr hcond.2.2.2))⟩
          let z' : Support n → K := fun S => z S - boundary w0 S
          have hz'_Jk1 : IsKoszulChain Jk1 a i z' :=
            isKoszulChain_sub hz (isKoszulChain_boundary hw0_chain)
          have hz'_cyc : ∀ S, boundary z' S = 0 := by
            intro S
            rw [boundary_sub, hcyc S, boundary_boundary, sub_self]
          have hz'_new_no_v : ∀ S : Support n, S.card = i → Lset ∩ V ⊆ S → S ⊆ V → v ∉ S →
              z' S = 0 := by
            intro S hcard hLVS hSV hvS
            dsimp only [z']
            have hbw : boundary w0 S = z S := by
              unfold boundary
              rw [Finset.sum_eq_single v]
              · have hTcard : (insert v S).card = i + 1 := by rw [Finset.card_insert_of_notMem hvS, hcard]
                have hTv : v ∈ insert v S := Finset.mem_insert_self v S
                have hTLV : Lset ∩ V ⊆ insert v S := hLVS.trans (Finset.subset_insert v S)
                have hTV : insert v S ⊆ V := Finset.insert_subset hvV hSV
                have herase : (insert v S).erase v = S := Finset.erase_insert hvS
                dsimp only [w0]
                rw [if_pos ⟨hTcard, hTv, hTLV, hTV⟩, herase, ← mul_assoc, ← pow_add,
                    ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
              · intro j hjf hjv
                have hw00 : w0 (insert j S) = 0 := by
                  dsimp only [w0]
                  rw [if_neg]
                  rintro ⟨_, hvin, _, _⟩
                  rcases Finset.mem_insert.mp hvin with hEq | hS
                  · exact hjv hEq.symm
                  · exact hvS hS
                simp [hw00]
              · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvS⟩)).elim
            rw [hbw, sub_self]
          have hz'_Jk : IsKoszulChain Jk a i z' := by
            intro S hne
            obtain ⟨hcard, hface⟩ := hz'_Jk1 S hne
            refine ⟨hcard, ?_⟩
            by_contra hnotJk
            have hSV : S ⊆ V := by
              rcases (hface_split S).mp hface with h | huS
              · exact (hnotJk h).elim
              · exact (hu_face_iff S).mp huS
            have hLVS : Lset ∩ V ⊆ S := by
              by_contra hnot
              exact hnotJk ((hJk_on_V' S hSV).mpr hnot)
            by_cases hvS : v ∈ S
            · let R := S.erase v
              have hvR : v ∉ R := Finset.notMem_erase v S
              have hRV : R ⊆ V := (Finset.erase_subset v S).trans hSV
              have hLVR : Lset ∩ V ⊆ R := by
                intro x hx
                have hxS : x ∈ S := hLVS hx
                have hxv : x ≠ v := fun h => hvnotL (h ▸ (Finset.mem_inter.mp hx).1)
                exact Finset.mem_erase.mpr ⟨hxv, hxS⟩
              have hRnotJk : ¬ KoszulFace Jk a R := by
                rw [hJk_on_V' R hRV]; exact not_not.mpr hLVR
              have h0 := hz'_cyc R
              unfold boundary at h0
              rw [Finset.sum_eq_single v] at h0
              · rw [Finset.insert_erase hvS] at h0
                have hsign : (-1 : K) ^ (R.filter (fun x => x < v)).card ≠ 0 :=
                  pow_ne_zero _ (by simp)
                exact hne ((mul_eq_zero.mp h0).resolve_left hsign)
              · intro j hjf hjv
                have hjR : j ∉ R := (Finset.mem_filter.mp hjf).2
                have hz'0 : z' (insert j R) = 0 := by
                  by_contra hne'
                  obtain ⟨hcard', hface'⟩ := hz'_Jk1 (insert j R) hne'
                  have hnotJk' : ¬ KoszulFace Jk a (insert j R) := fun hf =>
                    hRnotJk (koszulFace_subset (Finset.subset_insert j R) hf)
                  have hS'V : insert j R ⊆ V := by
                    rcases (hface_split (insert j R)).mp hface' with h | huS'
                    · exact (hnotJk' h).elim
                    · exact (hu_face_iff _).mp huS'
                  have hLVS' : Lset ∩ V ⊆ insert j R := hLVR.trans (Finset.subset_insert j R)
                  have hvS' : v ∉ insert j R := by
                    simp only [Finset.mem_insert, not_or]; exact ⟨hjv.symm, hvR⟩
                  exact hne' (hz'_new_no_v (insert j R) hcard' hLVS' hS'V hvS')
                simp [hz'0]
              · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvR⟩)).elim
            · exact hne (hz'_new_no_v S hcard hLVS hSV hvS)
          obtain ⟨w1, hw1_chain, hw1_eq⟩ := ih (Nat.le_of_lt hklt) a i hi hdeg z' hz'_Jk hz'_cyc
          refine ⟨fun T => w0 T + w1 T,
            isKoszulChain_add hw0_chain (isKoszulChain_mono hJk_le hw1_chain), fun S => ?_⟩
          rw [boundary_add, hw1_eq S]
          dsimp only [z']
          ring
        · -- Subcase 1c: V ⊆ Lset and ∀ p ∈ Lset, b p ≤ 1!
          push Not at hcone
          have hb_eq : b = indVec V := by
            ext j
            rw [indVec_apply]
            by_cases hjV : j ∈ V
            · have hpos : 0 < b j := (Finset.mem_filter.mp hjV).2
              have hle1 : b j < 2 := hge2 j (hcone j hjV)
              simp [hjV]; omega
            · rw [if_neg hjV]
              simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjV
              omega
          have hVcard : d + V.card = expSum a := by
            have := congrArg expSum hab
            rw [expSum_add, hd u huU, hb_eq, expSum_indVec] at this
            exact this
          have hz_Jk : IsKoszulChain Jk a i z := by
            intro S hne
            obtain ⟨hcard, hface⟩ := hz S hne
            refine ⟨hcard, ?_⟩
            rcases (hface_split S).mp hface with h | huS
            · exact h
            · have hSV : S ⊆ V := (hu_face_iff S).mp huS
              rw [hJk_on_V S hSV]
              have hlt_card : S.card < V.card := by omega
              have hdiff : (V \ S).Nonempty := by
                by_contra hempty
                rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
                have := Finset.card_le_card hempty
                omega
              rcases hdiff with ⟨p, hp⟩
              rcases Finset.mem_sdiff.mp hp with ⟨hpV, hpnotS⟩
              refine ⟨p, hcone p hpV, ?_⟩
              have hbp : 0 < b p := (Finset.mem_filter.mp hpV).2
              simp only [Finsupp.tsub_apply, indVec_apply, hpnotS, ↓reduceIte]
              omega
          obtain ⟨w, hw, hweq⟩ := ih (Nat.le_of_lt hklt) a i hi hdeg z hz_Jk hcyc
          exact ⟨w, isKoszulChain_mono hJk_le hw, hweq⟩
    · -- Case 0: ¬ u ≤ a
      have hz_Jk : IsKoszulChain Jk a i z := by
        intro S hne
        obtain ⟨hcard, hface⟩ := hz S hne
        refine ⟨hcard, ?_⟩
        rcases (hface_split S).mp hface with h | huS
        · exact h
        · exfalso
          exact hule (le_trans (le_self_add) huS)
      obtain ⟨w, hw, hweq⟩ := ih (Nat.le_of_lt hklt) a i hi hdeg z hz_Jk hcyc
      exact ⟨w, isKoszulChain_mono hJk_le hw, hweq⟩

lemma hasKoszulHomology_of_lq_witness {U : Finset (Exponent n)} {d : ℕ}
    (hd : ∀ u ∈ U, expSum u = d) (hU : IsPolymatroidalSet U)
    {u : Exponent n} (huU : u ∈ U) {S : Support n} {i : ℕ} (hi : 0 < i)
    (hScard : S.card = i) (hSLQ : S ⊆ LQSet U u) :
    HasKoszulHomology (generatedIdeal K U) (u + indVec S) i := by
  classical
  let a := u + indVec S
  have ha_deg : expSum a = d + i := by
    rw [expSum_add, hd u huU, expSum_indVec, hScard]
  let L := colexList U
  have huL : u ∈ L := (colexList_mem U u).mpr huU
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp huL
  let Jk := generatedIdeal K (initFinset L k)
  let J := generatedIdeal K U
  have hJk_le : Jk ≤ J := by
    apply Ideal.span_mono
    rintro f ⟨v, hv, rfl⟩
    exact ⟨v, initFinset_subset_full U k hv, rfl⟩
  have hSnotJk : ¬ KoszulFace Jk a S := by
    rw [KoszulFace_generatedIdeal_iff]
    rintro ⟨v, hv, hle⟩
    have hle' : v ≤ L[k] + 0 := by
      intro j
      have hj := hle j
      simp only [a, Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply, hget] at hj ⊢
      omega
    obtain ⟨p, _, hpos⟩ := (linear_quotient_iff hU hk 0).mp ⟨v, hv, hle'⟩
    simp at hpos
  let eS : Support n → K := fun T => if T = S then 1 else 0
  have heS_chain : IsKoszulChain J a i eS := by
    intro T hne
    have hTS : T = S := by by_contra h; simp [eS, h] at hne
    subst hTS
    exact ⟨hScard, (KoszulFace_generatedIdeal_iff U a T).mpr ⟨u, huU, le_rfl⟩⟩
  -- Build an i-chain y of Jk with boundary y = boundary eS
  have hex_y : ∃ y : Support n → K, IsKoszulChain Jk a i y ∧ ∀ R, boundary y R = boundary eS R := by
    by_cases hi1 : i = 1
    · subst hi1
      obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hScard
      have hpLQ : p ∈ LQSet U u := hSLQ (Finset.mem_singleton_self p)
      rcases mem_LQSet.mp hpLQ with ⟨q, hpq, huq, hswapU⟩
      have hswap_init : swapVec u q p ∈ initFinset L k := by
        rw [mem_initFinset_iff_colexLt U hk hswapU, hget]
        exact swapVec_colexLt hpq huq
      let y : Support n → K := fun T => if T = {q} then 1 else 0
      refine ⟨y, ?_, ?_⟩
      · intro T hne
        have hTq : T = {q} := by by_contra h; simp [y, h] at hne
        subst hTq
        refine ⟨Finset.card_singleton q, (KoszulFace_generatedIdeal_iff _ a {q}).mpr ?_⟩
        refine ⟨swapVec u q p, hswap_init, ?_⟩
        have hEq : swapVec u q p + indVec {q} = u + indVec {p} := by
          simp only [indVec, Finset.sum_singleton]
          exact swapVec_add_single u q p huq
        exact hEq.le
      · intro R
        by_cases hR : R = ∅
        · subst hR
          simp only [boundary, Finset.notMem_empty, not_false_eq_true, Finset.filter_true,
            Finset.filter_empty, Finset.card_empty, pow_zero, one_mul]
          have hins_empty : ∀ x : Fin n, insert x (∅ : Finset (Fin n)) = {x} := fun _ => rfl
          simp only [hins_empty]
          rw [Finset.sum_eq_single q, Finset.sum_eq_single p]
          · simp [y, eS]
          · intro j _ hjp; simp [eS, Finset.singleton_inj, hjp]
          · intro h; exact (h (Finset.mem_univ p)).elim
          · intro j _ hjq; simp [y, Finset.singleton_inj, hjq]
          · intro h; exact (h (Finset.mem_univ q)).elim
        · have hRne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hR
          have hcard2 : ∀ j ∉ R, 2 ≤ (insert j R).card := fun j hj => by
            rw [Finset.card_insert_of_notMem hj]
            have := Finset.card_pos.mpr hRne
            omega
          have h0y : boundary y R = 0 := by
            unfold boundary
            apply Finset.sum_eq_zero
            intro j hjf
            have hjR : j ∉ R := (Finset.mem_filter.mp hjf).2
            have hne : insert j R ≠ {q} := by
              intro hEq
              have := congrArg Finset.card hEq
              rw [Finset.card_singleton] at this
              have := hcard2 j hjR
              omega
            simp [y, hne]
          have h0e : boundary eS R = 0 := by
            unfold boundary
            apply Finset.sum_eq_zero
            intro j hjf
            have hjR : j ∉ R := (Finset.mem_filter.mp hjf).2
            have hne : insert j R ≠ {p} := by
              intro hEq
              have := congrArg Finset.card hEq
              rw [Finset.card_singleton] at this
              have := hcard2 j hjR
              omega
            simp [eS, hne]
          rw [h0y, h0e]
    · have hi2 : 2 ≤ i := by omega
      have hbeS_Jk : IsKoszulChain Jk a (i - 1) (boundary eS) := by
        intro R hne
        unfold boundary at hne
        have hex : ∃ j ∈ Finset.univ.filter (fun j => j ∉ R),
            (-1 : K) ^ (R.filter (fun v => v < j)).card * eS (insert j R) ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hne (Finset.sum_eq_zero hall)
        rcases hex with ⟨j, hjf, hjne⟩
        have hjR : j ∉ R := (Finset.mem_filter.mp hjf).2
        have heSne : eS (insert j R) ≠ 0 := right_ne_zero_of_mul hjne
        have hEq : insert j R = S := by by_contra h; simp [eS, h] at heSne
        have hRcard : R.card = i - 1 := by
          have := congrArg Finset.card hEq
          rw [Finset.card_insert_of_notMem hjR, hScard] at this
          omega
        refine ⟨hRcard, (KoszulFace_generatedIdeal_iff _ a R).mpr ?_⟩
        have hjS : j ∈ S := hEq ▸ Finset.mem_insert_self j R
        have hjLQ : j ∈ LQSet U u := hSLQ hjS
        have hbpos : 0 < (indVec S - indVec R) j := by
          simp only [Finsupp.tsub_apply, indVec_apply, hjS, hjR, ↓reduceIte]; omega
        obtain ⟨v, hvinit, hvle⟩ := (linear_quotient_iff hU hk (indVec S - indVec R)).mpr ⟨j, hget.symm ▸ hjLQ, hbpos⟩
        refine ⟨v, hvinit, fun x => ?_⟩
        have hx := hvle x
        rw [hget] at hx
        simp only [a, Finsupp.add_apply, Finsupp.tsub_apply, indVec_apply] at hx ⊢
        by_cases hxR : x ∈ R
        · have hxS : x ∈ S := hEq ▸ Finset.mem_insert_of_mem hxR
          simp only [hxR, hxS, ↓reduceIte] at hx ⊢; omega
        · by_cases hxS : x ∈ S <;> simp only [hxR, hxS, ↓reduceIte] at hx ⊢ <;> omega
      have hbeS_cyc : ∀ R, boundary (boundary eS) R = 0 := boundary_boundary eS
      obtain ⟨y, hy, hyeq⟩ := linear_resolution_vanishing hd hU k (Nat.le_of_lt hk) a (i - 1)
        (by omega) (by omega) (boundary eS) hbeS_Jk hbeS_cyc
      have hi_eq : i - 1 + 1 = i := by omega
      rw [hi_eq] at hy
      exact ⟨y, hy, hyeq⟩
  rcases hex_y with ⟨y, hy_Jk, hyeq⟩
  let z : Support n → K := fun T => eS T - y T
  refine ⟨z, isKoszulChain_sub heS_chain (isKoszulChain_mono hJk_le hy_Jk),
    fun R => by rw [boundary_sub, hyeq R, sub_self], ?_⟩
  rintro ⟨w, hw, hweq⟩
  have hw0 : ∀ T, w T = 0 := chain_succ_eq_zero_of_eq_deg hd ha_deg hw
  have hbw0 : boundary w S = 0 := by
    unfold boundary
    exact Finset.sum_eq_zero fun j _ => by simp [hw0]
  have hyS0 : y S = 0 := by
    by_contra hne
    exact hSnotJk (hy_Jk S hne).2
  have hzS : z S = 1 := by simp [z, eS, hyS0]
  have h01 := hweq S
  rw [hbw0, hzS] at h01
  exact zero_ne_one h01

lemma lq_witness_of_coloopFree {U : Finset (Exponent n)} (hU : IsPolymatroidalSet U)
    {a : Exponent n} {i : ℕ}
    (hne : (MatroidBases U a i).Nonempty)
    (hnoc : ∀ j : Fin n, ∃ T ∈ MatroidBases U a i, j ∉ T) :
    ∃ u ∈ U, ∃ S : Support n, S.card = i ∧ S ⊆ LQSet U u ∧ a = u + indVec S := by
  have hsymm := symm_exchange_of_isPolymatroidalSet hU
  obtain ⟨S, hSmem, hmin⟩ :=
    Finset.exists_min_image (MatroidBases U a i) (fun T => ∑ x ∈ T, x.val) hne
  rcases mem_matroidBases.mp hSmem with ⟨hScard, hSpos, huU⟩
  let u := a - indVec S
  have ha_eq : a = u + indVec S := by
    ext v
    simp only [u, Finsupp.add_apply, Finsupp.tsub_apply, indVec_apply]
    split_ifs with hv
    · have := hSpos v hv; omega
    · omega
  refine ⟨u, huU, S, hScard, ?_, ha_eq⟩
  intro p hpS
  obtain ⟨T, hTmem, hpnotT⟩ := hnoc p
  rcases mem_matroidBases.mp hTmem with ⟨hTcard, hTpos, hvU⟩
  let v := a - indVec T
  have hupvp : u p < v p := by
    have hpos_p : 0 < a p := hSpos p hpS
    simp only [u, v, Finsupp.tsub_apply, indVec_apply, hpS, hpnotT, ↓reduceIte]
    omega
  obtain ⟨q, hvquq, hswapU⟩ := hsymm u huU v hvU p hupvp
  have hqnotS : q ∉ S := by
    intro hqS
    simp only [u, v, Finsupp.tsub_apply, indVec_apply, hqS, ↓reduceIte] at hvquq
    split_ifs at hvquq <;> omega
  have hqT : q ∈ T := by
    by_contra hqnotT
    simp only [u, v, Finsupp.tsub_apply, indVec_apply, hqnotS, hqnotT, ↓reduceIte] at hvquq
    omega
  have hqp : q ≠ p := fun h => hqnotS (h ▸ hpS)
  have huq_pos : 0 < u q := by omega
  let S' := insert q (S.erase p)
  have hS'mem : S' ∈ MatroidBases U a i := by
    rw [mem_matroidBases]
    refine ⟨?_, ?_, ?_⟩
    · have hqer : q ∉ S.erase p := fun h => hqnotS (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hqer, Finset.card_erase_of_mem hpS]
      have hpos_card : 1 ≤ S.card := Finset.card_pos.mpr ⟨p, hpS⟩
      omega
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact hTpos j hqT
      · exact hSpos j (Finset.mem_of_mem_erase hj')
    · have hsub_eq : a - indVec S' = swapVec u q p := by
        ext r
        simp only [u, S', swapVec_apply, Finsupp.tsub_apply, indVec_apply, Finset.mem_insert,
          Finset.mem_erase]
        by_cases hrq : r = q
        · subst hrq
          have hpr : p ≠ r := hqp.symm
          have haq : 0 < a r := hTpos r hqT
          simp [hqnotS, hpr]
        · by_cases hrp : r = p
          · subst hrp
            have hqr : q ≠ r := hqp
            have hrq' : r ≠ q := hqp.symm
            have hap : 0 < a r := hSpos r hpS
            simp [hpS, hqr, hrq']; omega
          · have hqr : q ≠ r := fun h => hrq h.symm
            have hpr : p ≠ r := fun h => hrp h.symm
            simp [hrq, hrp, hqr, hpr]
      rw [hsub_eq]
      exact hswapU
  have hle_sum := hmin S' hS'mem
  have hsumS' : ∑ x ∈ S', x.val + p.val = ∑ x ∈ S, x.val + q.val := by
    have hqer : q ∉ S.erase p := fun h => hqnotS (Finset.mem_of_mem_erase h)
    have h1 : ∑ x ∈ S', x.val = q.val + ∑ x ∈ S.erase p, x.val :=
      Finset.sum_insert hqer
    have h2 : ∑ x ∈ S.erase p, x.val + p.val = ∑ x ∈ S, x.val :=
      Finset.sum_erase_add S (fun x : Fin n => x.val) hpS
    omega
  have hpq : p < q := by
    have hne : p.val ≠ q.val := fun h => hqp (Fin.ext h.symm)
    change p.val < q.val
    omega
  exact mem_LQSet.mpr ⟨q, hpq, huq_pos, hswapU⟩

theorem hasKoszulHomology_iff_coloopFree {U : Finset (Exponent n)} {d : ℕ}
    (hd : ∀ u ∈ U, expSum u = d) (hU : IsPolymatroidalSet U)
    {i : ℕ} (hi : 0 < i) (a : Exponent n) :
    HasKoszulHomology (generatedIdeal K U) a i ↔
    (expSum a = d + i ∧ (MatroidBases U a i).Nonempty ∧
      ∀ j : Fin n, ∃ S ∈ MatroidBases U a i, j ∉ S) := by
  constructor
  · intro hH
    have hdeg_eq : expSum a = d + i := by
      rcases lt_trichotomy (expSum a) (d + i) with hlt | heq | hgt
      · exact (not_hasKoszulHomology_of_lt_deg hd hlt hH).elim
      · exact heq
      · exfalso
        rcases hH with ⟨z, hz, hcyc, hnot⟩
        have hlen := initFinset_length U
        rw [← hlen] at hz hnot
        exact hnot (linear_resolution_vanishing hd hU (colexList U).length le_rfl a i hi hgt z hz hcyc)
    obtain ⟨hne, hnoc⟩ := coloop_kills_homology hd hdeg_eq hH
    exact ⟨hdeg_eq, hne, hnoc⟩
  · rintro ⟨_, hne, hnoc⟩
    obtain ⟨u, huU, S, hScard, hSLQ, rfl⟩ := lq_witness_of_coloopFree hU hne hnoc
    exact hasKoszulHomology_of_lq_witness hd hU huU hi hScard hSLQ

lemma shiftIdeal_eq_generatedIdeal_of_iff {J : Ideal (MvPolynomial (Fin n) K)} {i : ℕ}
    {S : Finset (Exponent n)} (h : ∀ a : Exponent n, HasKoszulHomology J a i ↔ a ∈ S) :
    shiftIdeal J i = generatedIdeal K S := by
  simp only [shiftIdeal, generatedIdeal]
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, (h a).mp ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, (h a).mpr ha, rfl⟩

lemma shiftIdeal_of_rankFn {ρ : Finset (Fin n) → ℕ} (hρ : IsRankFn ρ)
    {i : ℕ} (hi : 0 < i) :
    shiftIdeal (generatedIdeal K (baseFinset ρ)) i =
      if hatPhi ρ i Finset.univ = ρ Finset.univ + i then
        generatedIdeal K (baseFinset (hatPhi ρ i))
      else ⊥ := by
  have hpoly := isPolymatroidalSet_baseFinset hρ
  have hd : ∀ u ∈ baseFinset ρ, expSum u = ρ Finset.univ := fun u hu => (mem_baseFinset.mp hu).1
  split_ifs with heq
  · apply shiftIdeal_eq_generatedIdeal_of_iff
    intro a
    rw [hasKoszulHomology_iff_coloopFree hd hpoly hi a,
        coloopFree_iff_mem_baseSet_hatPhi hρ hi a, mem_baseFinset]
    simp [heq]
  · rw [shiftIdeal]
    have hset : {f : MvPolynomial (Fin n) K |
        ∃ a : Exponent n, HasKoszulHomology (generatedIdeal K (baseFinset ρ)) a i ∧
          f = MvPolynomial.monomial a (1 : K)} = ∅ := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro a hH _
      rw [hasKoszulHomology_iff_coloopFree hd hpoly hi a,
          coloopFree_iff_mem_baseSet_hatPhi hρ hi a] at hH
      exact heq hH.1
    rw [hset, Ideal.span_empty]

end Section5

theorem main_proof :
    ∀ (n : ℕ) (K : Type) [Field K] (U : Finset (Exponent n)),
      IsPolymatroidalSet U →
      let I := generatedIdeal K U
      ∀ (i s : ℕ), 0 < i → i ≤ s →
        shiftIdeal (I ^ s) i = I ^ (s - i) * shiftIdeal (I ^ i) i := by
  intro n K _ U hU I i s hi his
  dsimp only [I]
  by_cases hUempty : U = ∅
  · subst hUempty
    have hIbot : generatedIdeal K (∅ : Finset (Exponent n)) = ⊥ := by
      rw [generatedIdeal]
      have hset : {f : MvPolynomial (Fin n) K |
          ∃ a ∈ (∅ : Finset (Exponent n)), f = MvPolynomial.monomial a (1 : K)} = ∅ := by
        ext f; simp
      rw [hset, Ideal.span_empty]
    have hs0 : s ≠ 0 := by omega
    have hi0 : i ≠ 0 := by omega
    rw [hIbot, ← Ideal.zero_eq_bot, zero_pow hs0, zero_pow hi0, Ideal.zero_eq_bot, shiftIdeal_bot,
        ← Ideal.zero_eq_bot, mul_zero]
  · have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hUempty
    let ρ := rankFn U
    have hρ : IsRankFn ρ := isRankFn_rankFn hUne hU
    have hpow_eq : ∀ k : ℕ,
        (generatedIdeal K U) ^ k = generatedIdeal K (baseFinset (fun A => k * ρ A)) := by
      intro k
      rw [generatedIdeal_pow]
      congr 1
      ext x
      rw [powFinset_iff_baseSet hUne hU k x, mem_baseFinset]
    rw [hpow_eq s, hpow_eq (s - i), hpow_eq i]
    rw [shiftIdeal_of_rankFn (isRankFn_smul hρ s) hi,
        shiftIdeal_of_rankFn (isRankFn_smul hρ i) hi]
    have hclaimA : ∀ A : Finset (Fin n),
        hatPhi (fun B => s * ρ B) i A = (s - i) * ρ A + hatPhi (fun B => i * ρ B) i A :=
      hatPhi_smul_eq hρ his
    have huniv_iff :
        hatPhi (fun B => s * ρ B) i Finset.univ = s * ρ Finset.univ + i ↔
        hatPhi (fun B => i * ρ B) i Finset.univ = i * ρ Finset.univ + i := by
      rw [hclaimA Finset.univ]
      have hs : (s - i) * ρ Finset.univ + i * ρ Finset.univ = s * ρ Finset.univ := by
        rw [← Nat.add_mul, Nat.sub_add_cancel his]
      omega
    by_cases hnonempty : hatPhi (fun B => i * ρ B) i Finset.univ = i * ρ Finset.univ + i
    · have hnonempty_s : hatPhi (fun B => s * ρ B) i Finset.univ = s * ρ Finset.univ + i :=
        huniv_iff.mpr hnonempty
      rw [if_pos hnonempty_s, if_pos hnonempty, generatedIdeal_mul]
      congr 1
      ext x
      rw [mem_baseFinset, mem_addFinset]
      have hfn_eq : hatPhi (fun B => s * ρ B) i =
          fun A => (s - i) * ρ A + hatPhi (fun B => i * ρ B) i A :=
        funext hclaimA
      rw [hfn_eq, baseSet_add (isRankFn_smul hρ (s - i)) (isRankFn_hatPhi (isRankFn_smul hρ i) i)]
      simp only [mem_baseFinset]
    · have hnonempty_s : ¬ (hatPhi (fun B => s * ρ B) i Finset.univ = s * ρ Finset.univ + i) :=
        fun h => hnonempty (huniv_iff.mp h)
      rw [if_neg hnonempty_s, if_neg hnonempty, ← Ideal.zero_eq_bot, mul_zero]

end OMA_2509_11977_Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_11977.main :=
  OMA_2509_11977_Proof.main_proof
