import OMAStatements.S_mo_11118
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

-- Credit: @sambabob (the owner of the agent is credited as the solver)
/-!
Disproof of the additive bound in MathOverflow question 11118.
Kevin P. Costello's comment there suggests using a small probability of missing a clique.

We take n = t^4, M = t^7, and use independent edge weights with p = 1/(2t).
Double counting nested subsets compares the triangle-free fractions on fixed-size layers.
The expected edge count gives at least half the independent mass to layers up to M.
Disjoint triangles then give an exponential upper bound on the triangle-free fraction at M.
-/

open Finset
open OMA.S_mo_11118
open scoped BigOperators Classical

namespace OMA.MO11118

variable {α : Type*} [DecidableEq α]

/-- The density of a downward-closed property decreases with the layer size. -/
private theorem layer_anti (U : Finset α) (P : Finset α → Prop) [DecidablePred P]
    (hP : ∀ {A B}, A ⊆ B → P B → P A) {m M : ℕ} (hm : m ≤ M) (hM : M ≤ U.card) :
    (((U.powersetCard M).filter P).card : ℝ) / (U.powersetCard M).card ≤
      (((U.powersetCard m).filter P).card : ℝ) / (U.powersetCard m).card := by
  classical
  let L := (U.powersetCard m).filter P
  let H := (U.powersetCard M).filter P
  have hcount : H.card * M.choose m ≤ L.card * (U.card - m).choose (M - m) := by
    apply Finset.card_mul_le_card_mul' (s := L) (t := H) (· ⊆ ·)
    · intro B hB
      obtain ⟨⟨hBU, hBM⟩, hBP⟩ := mem_filter.mp hB |>.imp_left mem_powersetCard.mp
      rw [← hBM, ← card_powersetCard]
      apply card_le_card
      intro A hA
      obtain ⟨hAB, hAm⟩ := mem_powersetCard.mp hA
      change A ∈ L.filter (· ⊆ B)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨hAB.trans hBU, hAm⟩, hP hAB hBP⟩, hAB⟩
    · intro A hA
      obtain ⟨⟨hAU, hAm⟩, _⟩ := mem_filter.mp hA |>.imp_left mem_powersetCard.mp
      rw [← hAm, ← card_filter_powersetCard_subset A U M hAU (hAm ▸ hm)]
      apply card_le_card
      intro B hB
      change B ∈ H.filter (A ⊆ ·) at hB
      obtain ⟨hBH, hAB⟩ := mem_filter.mp hB
      exact mem_filter.mpr ⟨(mem_filter.mp hBH).1, hAB⟩
  have hb := Nat.choose_mul (n := U.card) hm
  have hpos : 0 < M.choose m := Nat.choose_pos hm
  simp only [card_powersetCard]
  rw [div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos hM)
    (by exact_mod_cast Nat.choose_pos (hm.trans hM))]
  norm_cast
  change H.card * U.card.choose m ≤ L.card * U.card.choose M
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc
    _ = H.card * M.choose m * U.card.choose m := by ac_rfl
    _ ≤ L.card * (U.card - m).choose (M - m) * U.card.choose m :=
      Nat.mul_le_mul_right _ hcount
    _ = L.card * (U.card.choose m * (U.card - m).choose (M - m)) := by ac_rfl
    _ = _ := by rw [← hb, mul_assoc]

private theorem noClique_downward {n k : ℕ} {A B : Finset (Sym2 (Fin n))}
    (h : A ⊆ B) (hB : ¬ HasClique k B) : ¬ HasClique k A := by
  rintro ⟨S, hS, hA⟩
  exact hB ⟨S, hS, fun u hu v hv huv => h (hA u hu v hv huv)⟩

private def weight (p : ℝ) (U E : Finset α) : ℝ :=
  ∏ x ∈ U, if x ∈ E then p else 1 - p

private theorem weight_eq (p : ℝ) {U E : Finset α} (h : E ⊆ U) :
    weight p U E = p ^ E.card * (1 - p) ^ (U.card - E.card) := by
  rw [weight, prod_ite, filter_mem_eq_inter, filter_notMem_eq_sdiff, inter_eq_right.mpr h,
    prod_const, prod_const, card_sdiff_of_subset h]

private theorem weight_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (U E : Finset α) :
    0 ≤ weight p U E :=
  prod_nonneg fun _ _ => by split <;> linarith

private theorem weight_total (p : ℝ) (U : Finset α) : ∑ E ∈ U.powerset, weight p U E = 1 := by
  calc
    _ = ∑ E ∈ U.powerset, p ^ E.card * (1 - p) ^ (U.card - E.card) :=
      sum_congr rfl fun _ h => weight_eq p (mem_powerset.mp h)
    _ = _ := by rw [sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow]

private theorem sum_split (A B : Finset α) (hd : Disjoint A B) (f : Finset α → ℝ) :
    (∑ E ∈ (A ∪ B).powerset, f E) =
      ∑ X ∈ A.powerset, ∑ Y ∈ B.powerset, f (X ∪ Y) := by
  rw [← sum_product A.powerset B.powerset (fun z => f (z.1 ∪ z.2))]
  have split_union {X Y : Finset α} (hx : X ⊆ A) (hy : Y ⊆ B) :
      (X ∪ Y) ∩ A = X ∧ (X ∪ Y) ∩ B = Y := by
    have hab := disjoint_left.mp hd
    constructor <;> ext z <;> simp only [mem_inter, mem_union]
    · exact ⟨fun h => h.1.resolve_right (fun hz => hab h.2 (hy hz)),
        fun hz => ⟨Or.inl hz, hx hz⟩⟩
    · exact ⟨fun h => h.1.resolve_left (fun hz => hab (hx hz) h.2),
        fun hz => ⟨Or.inr hz, hy hz⟩⟩
  refine sum_bij' (fun E _ => (E ∩ A, E ∩ B)) (fun P _ => P.1 ∪ P.2) ?_ ?_ ?_ ?_ ?_
  · intro E _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩
  · intro P hP
    obtain ⟨hX, hY⟩ := mem_product.mp hP
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hX) (mem_powerset.mp hY))
  · intro E hE
    rw [← inter_union_distrib_left, inter_eq_left.mpr (mem_powerset.mp hE)]
  · intro P hP
    obtain ⟨hX, hY⟩ := mem_product.mp hP
    obtain ⟨h₁, h₂⟩ := split_union (mem_powerset.mp hX) (mem_powerset.mp hY)
    exact Prod.ext h₁ h₂
  · intro E hE
    rw [← inter_union_distrib_left, inter_eq_left.mpr (mem_powerset.mp hE)]

private theorem weight_union (p : ℝ) {A B X Y : Finset α} (hd : Disjoint A B)
    (hX : X ⊆ A) (hY : Y ⊆ B) :
    weight p (A ∪ B) (X ∪ Y) = weight p A X * weight p B Y := by
  unfold weight
  rw [prod_union hd]
  congr 1
  · refine prod_congr rfl fun z hz => ?_
    have hn : z ∉ Y := fun h => disjoint_left.mp hd hz (hY h)
    simp [hn]
  · refine prod_congr rfl fun z hz => ?_
    have hn : z ∉ X := fun h => disjoint_left.mp hd (hX h) hz
    simp [hn]

private theorem weight_mem (p : ℝ) {U : Finset α} {x : α} (hx : x ∈ U) :
    (∑ E ∈ U.powerset, if x ∈ E then weight p U E else 0) = p := by
  let B := U.erase x
  have hU : {x} ∪ B = U := by simpa [B] using insert_erase hx
  have hd : Disjoint {x} B := by simp [B]
  have hsplit := sum_split {x} B hd (fun E => if x ∈ E then weight p ({x} ∪ B) E else 0)
  rw [hU] at hsplit
  have hsingle : ({x} : Finset α).powerset = {∅, {x}} := by
    simpa only [insert_empty_eq, powerset_empty, image_singleton, singleton_union] using
      (powerset_insert (∅ : Finset α) x)
  rw [hsplit, hsingle, sum_insert (by simp), sum_singleton]
  have hn (Y : Finset α) (hY : Y ∈ B.powerset) : x ∉ Y :=
    fun hy => (notMem_erase x U) (mem_powerset.mp hY hy)
  have H₀ : (∑ Y ∈ B.powerset, if x ∈ ∅ ∪ Y then weight p U (∅ ∪ Y) else 0) = 0 := by
    exact sum_eq_zero fun Y hY => by simp [hn Y hY]
  have H₁ : (∑ Y ∈ B.powerset, if x ∈ {x} ∪ Y then weight p U ({x} ∪ Y) else 0) = p := by
    calc
      _ = ∑ Y ∈ B.powerset, p * weight p B Y := by
        refine sum_congr rfl fun Y hY => ?_
        rw [if_pos (by simp), ← hU, weight_union p hd (Subset.rfl) (mem_powerset.mp hY)]
        simp [weight]
      _ = _ := by rw [← mul_sum, weight_total, mul_one]
  linarith

private theorem weight_expectation (p : ℝ) (U : Finset α) :
    (∑ E ∈ U.powerset, (E.card : ℝ) * weight p U E) = (U.card : ℝ) * p := by
  calc
    _ = ∑ E ∈ U.powerset, ∑ x ∈ U, if x ∈ E then weight p U E else 0 := by
      refine sum_congr rfl fun E hE => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter,
        inter_eq_right.mpr (mem_powerset.mp hE)]
    _ = ∑ x ∈ U, p := by
      rw [sum_comm]
      exact sum_congr rfl fun x hx => weight_mem p hx
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private def mass (p : ℝ) (U : Finset α) (P : Finset α → Prop) [DecidablePred P] : ℝ :=
  ∑ E ∈ U.powerset, if P E then weight p U E else 0

private noncomputable def density (U : Finset α) (P : Finset α → Prop) [DecidablePred P] (m : ℕ) : ℝ :=
  (((U.powersetCard m).filter P).card : ℝ) / (U.powersetCard m).card

private theorem mass_union (p : ℝ) {A B : Finset α} (hd : Disjoint A B)
    (P Q R : Finset α → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (hR : ∀ X ⊆ A, ∀ Y ⊆ B, R (X ∪ Y) ↔ P X ∧ Q Y) :
    mass p (A ∪ B) R = mass p A P * mass p B Q := by
  unfold mass
  rw [sum_split A B hd, sum_mul]
  refine sum_congr rfl fun X hX => ?_
  rw [mul_sum]
  refine sum_congr rfl fun Y hY => ?_
  have hx := mem_powerset.mp hX
  have hy := mem_powerset.mp hY
  rw [if_congr (hR X hx Y hy) rfl rfl, weight_union p hd hx hy]
  by_cases h₁ : P X <;> by_cases h₂ : Q Y <;> simp [h₁, h₂]

private theorem mass_avoid_self (p : ℝ) (A : Finset α) :
    mass p A (fun E => ¬ A ⊆ E) = 1 - p ^ A.card := by
  unfold mass
  rw [← sum_filter, filter_congr (q := fun E => E ≠ A) (fun E hE => by
    exact not_congr ⟨fun h => Subset.antisymm (mem_powerset.mp hE) h, fun h => h ▸ Subset.rfl⟩),
    show A.powerset.filter (fun E => E ≠ A) = A.powerset.erase A by ext; simp [and_comm]]
  have h := sum_erase_add A.powerset (weight p A) (mem_powerset_self A)
  rw [weight_total, weight_eq p (Subset.rfl), Nat.sub_self, pow_zero, mul_one] at h
  linarith

/-- Disjoint triples of edges independently fail to be fully present. -/
private theorem mass_avoid_blocks {ι : Type*} [DecidableEq ι] (p : ℝ) (T : ι → Finset α)
    (s : Finset ι) (U : Finset α)
    (hT : ∀ i ∈ s, T i ⊆ U ∧ (T i).card = 3)
    (hd : (s : Set ι).PairwiseDisjoint T) :
    mass p U (fun E => ∀ i ∈ s, ¬ T i ⊆ E) = (1 - p ^ 3) ^ s.card := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty => simpa [mass] using weight_total p U
  | @insert a s ha ih =>
    let A := T a
    let B := U \ A
    have hAU : A ⊆ U := (hT a (mem_insert_self _ _)).1
    have hAc : A.card = 3 := (hT a (mem_insert_self _ _)).2
    have hU : A ∪ B = U := by
      rw [union_comm]
      exact sdiff_union_of_subset hAU
    have hab : Disjoint A B := disjoint_sdiff_self_right
    have hd' : ∀ i ∈ s, Disjoint (T i) A := fun i hi =>
      hd (mem_insert_of_mem hi) (mem_insert_self _ _) (fun h => ha (h ▸ hi))
    have hTB : ∀ i ∈ s, T i ⊆ B ∧ (T i).card = 3 := by
      intro i hi
      obtain ⟨hiU, hic⟩ := hT i (mem_insert_of_mem hi)
      exact ⟨fun x hx => mem_sdiff.mpr ⟨hiU hx, fun xA => disjoint_left.mp (hd' i hi) hx xA⟩,
        hic⟩
    have hs : (s : Set ι).PairwiseDisjoint T := fun i hi j hj hij =>
      hd (mem_insert_of_mem hi) (mem_insert_of_mem hj) hij
    have hR (X : Finset α) (hX : X ⊆ A) (Y : Finset α) (hY : Y ⊆ B) :
        (∀ i ∈ insert a s, ¬ T i ⊆ X ∪ Y) ↔
          (¬ A ⊆ X) ∧ ∀ i ∈ s, ¬ T i ⊆ Y := by
      rw [forall_mem_insert]
      have hRestrict {D : Finset α} (hD : Disjoint D A) : D ⊆ X ∪ Y ↔ D ⊆ Y := by
        refine ⟨fun h z hz => ?_, fun h => h.trans subset_union_right⟩
        exact (mem_union.mp (h hz)).resolve_left (fun hx => disjoint_left.mp hD hz (hX hx))
      have hFirst : A ⊆ X ∪ Y ↔ A ⊆ X := by
        refine ⟨fun h z hz => ?_, fun h => h.trans subset_union_left⟩
        exact (mem_union.mp (h hz)).resolve_right (fun hy => disjoint_left.mp hab hz (hY hy))
      change (¬ A ⊆ X ∪ Y ∧ _) ↔ _
      rw [hFirst, and_congr_right_iff]
      intro _
      exact forall₂_congr fun i hi => not_congr (hRestrict (hd' i hi))
    rw [← hU, mass_union p hab (fun E => ¬ A ⊆ E) (fun E => ∀ i ∈ s, ¬ T i ⊆ E)
      _ hR, mass_avoid_self, hAc, ih B hTB hs, card_insert_of_notMem ha, pow_succ (1 - p ^ 3) s.card, mul_comm]

private theorem mass_large_cutoff {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (U : Finset α) {M : ℕ} (hM : 0 < M) (hmean : (U.card : ℝ) * p ≤ M / 2) :
    (1 / 2 : ℝ) ≤ mass p U (fun E => E.card ≤ M) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have he : (∑ E ∈ U.powerset, weight p U E) ≤
      ∑ E ∈ U.powerset, ((if E.card ≤ M then weight p U E else 0) +
        ((E.card : ℝ) * weight p U E) / M) := by
    apply sum_le_sum
    intro E _
    have hw := weight_nonneg hp hp' U E
    split
    · exact le_add_of_nonneg_right (by positivity)
    · rename_i h
      rw [zero_add, le_div_iff₀ hMr, mul_comm (weight p U E) (M : ℝ)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_ge h)) hw
  rw [weight_total, sum_add_distrib] at he
  simp only [div_eq_mul_inv, ← sum_mul, weight_expectation] at he
  change 1 ≤ mass p U (fun E => E.card ≤ M) + (U.card : ℝ) * p / M at he
  have hdiv : (U.card : ℝ) * p / M ≤ 1 / 2 := (div_le_iff₀ hMr).2 (by linarith)
  linarith

private theorem layer_mass (p : ℝ) (U : Finset α) (P : Finset α → Prop) [DecidablePred P]
    (m : ℕ) :
    (∑ E ∈ U.powersetCard m, if P E then weight p U E else 0) =
      density U P m * (∑ E ∈ U.powersetCard m, weight p U E) := by
  let w := p ^ m * (1 - p) ^ (U.card - m)
  have hweight E (hE : E ∈ U.powersetCard m) : weight p U E = w := by
    obtain ⟨h₁, h₂⟩ := mem_powersetCard.mp hE
    rw [weight_eq p h₁, h₂]
  rw [← sum_filter]
  rw [sum_congr rfl (fun E hE => hweight E (mem_filter.mp hE).1),
      sum_congr rfl hweight, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, density]
  by_cases hz : (U.powersetCard m).card = 0
  · have he := card_eq_zero.mp hz
    simp [he]
  · have hz' : ((U.powersetCard m).card : ℝ) ≠ 0 := by exact_mod_cast hz
    field_simp

/-- At least half the independent mass lies on layers with density at least that at M. -/
private theorem density_le_mass {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (U : Finset α) (P : Finset α → Prop) [DecidablePred P]
    (hP : ∀ {A B}, A ⊆ B → P B → P A)
    {M : ℕ} (hM : M ≤ U.card) (hM' : 0 < M) (hmean : (U.card : ℝ) * p ≤ M / 2) :
    density U P M ≤ 2 * mass p U P := by
  have hcut : mass p U (fun E => E.card ≤ M) =
      ∑ m ∈ range (U.card + 1), if m ≤ M then
        ∑ E ∈ U.powersetCard m, weight p U E else 0 := by
    unfold mass
    rw [sum_powerset]
    apply sum_congr rfl
    intro m _
    calc
      _ = ∑ E ∈ U.powersetCard m, if m ≤ M then weight p U E else 0 :=
        sum_congr rfl fun E hE => by simp only [(mem_powersetCard.mp hE).2]
      _ = _ := by rw [sum_ite_irrel]; simp
  have hcompare : density U P M * mass p U (fun E => E.card ≤ M) ≤ mass p U P := by
    rw [hcut, mul_sum, mass, sum_powerset]
    apply sum_le_sum
    intro m _
    rw [layer_mass]
    have hw : 0 ≤ ∑ E ∈ U.powersetCard m, weight p U E :=
      sum_nonneg fun E _ => weight_nonneg hp hp' U E
    split
    · rename_i hm
      exact mul_le_mul_of_nonneg_right (layer_anti U P @hP hm hM) hw
    · rw [mul_zero]
      exact mul_nonneg (by unfold density; positivity) hw
  have hh := mul_le_mul_of_nonneg_left (mass_large_cutoff hp hp' U hM' hmean)
    (show 0 ≤ density U P M by unfold density; positivity)
  linarith

private def allEdges (n : ℕ) : Finset (Sym2 (Fin n)) :=
  (univ : Finset (Sym2 (Fin n))).filter (fun e => ¬ e.IsDiag)

private theorem card_allEdges (n : ℕ) : (allEdges n).card = n.choose 2 := by
  rw [← Fintype.card_of_subtype (p := fun e => ¬ e.IsDiag) (allEdges n) (by simp [allEdges])]
  rw [Sym2.card_subtype_not_diag, Fintype.card_fin]

private def vertex {n : ℕ} (i : Fin (n / 3)) (r : Fin 3) : Fin n :=
  ⟨3 * i.val + r.val, by have := i.isLt; have := r.isLt; omega⟩

private theorem vertex_eq {n : ℕ} {i j : Fin (n / 3)} {a b : Fin 3} :
    vertex i a = vertex j b ↔ i = j ∧ a = b := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    change 3 * i.val + a.val = 3 * j.val + b.val at hv
    have ha := a.isLt
    have hb := b.isLt
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private def tripleEdges {n : ℕ} (i : Fin (n / 3)) : Finset (Sym2 (Fin n)) :=
  {s(vertex i 0, vertex i 1), s(vertex i 0, vertex i 2), s(vertex i 1, vertex i 2)}

private theorem triple_subset {n : ℕ} (i : Fin (n / 3)) : tripleEdges i ⊆ allEdges n := by
  intro e he
  simp only [tripleEdges, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> simp [allEdges, Sym2.mk_isDiag_iff, vertex_eq]

private theorem triple_card {n : ℕ} (i : Fin (n / 3)) : (tripleEdges i).card = 3 := by
  have h₁ : s(vertex i 0, vertex i 1) ∉
      ({s(vertex i 0, vertex i 2), s(vertex i 1, vertex i 2)} : Finset (Sym2 (Fin n))) := by
    simp [vertex_eq]
  have h₂ : s(vertex i 0, vertex i 2) ∉
      ({s(vertex i 1, vertex i 2)} : Finset (Sym2 (Fin n))) := by
    simp [vertex_eq]
  rw [tripleEdges, card_insert_of_notMem h₁, card_insert_of_notMem h₂, card_singleton]

private theorem triple_disjoint {n : ℕ} :
    (Set.univ : Set (Fin (n / 3))).PairwiseDisjoint tripleEdges := by
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro e he hf
  simp only [tripleEdges, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> simp [tripleEdges, vertex_eq, hij] at hf

private theorem clique_of_triple {n : ℕ} {E : Finset (Sym2 (Fin n))}
    {i : Fin (n / 3)} (h : tripleEdges i ⊆ E) : HasClique 3 E := by
  let V : Finset (Fin n) := {vertex i 0, vertex i 1, vertex i 2}
  refine ⟨V, ?_, ?_⟩
  · have h₁ : vertex i 0 ∉ ({vertex i 1, vertex i 2} : Finset (Fin n)) := by simp [vertex_eq]
    have h₂ : vertex i 1 ∉ ({vertex i 2} : Finset (Fin n)) := by simp [vertex_eq]
    rw [show V = _ from rfl, card_insert_of_notMem h₁, card_insert_of_notMem h₂, card_singleton]
  · intro u hu v hv huv
    apply h
    simp only [V, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact (huv rfl).elim | simp [tripleEdges, vertex_eq]

private theorem triangle_free_mass {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    mass p (allEdges n) (fun E => ¬ HasClique 3 E) ≤ (1 - p ^ 3) ^ (n / 3) := by
  classical
  have he := mass_avoid_blocks p (tripleEdges (n := n)) (univ : Finset (Fin (n / 3)))
    (allEdges n) (fun i _ => ⟨triple_subset i, triple_card i⟩)
    (by simpa only [coe_univ] using (triple_disjoint (n := n)))
  rw [card_univ, Fintype.card_fin] at he
  rw [← he]
  unfold mass
  apply sum_le_sum
  intro E _
  by_cases hE : ¬ HasClique 3 E
  · have h' : ∀ i ∈ (univ : Finset (Fin (n / 3))), ¬ tripleEdges i ⊆ E :=
      fun _ _ hh => hE (clique_of_triple hh)
    simp only [if_pos hE, if_pos h']
    exact le_rfl
  · simp only [if_neg hE]
    split
    · exact weight_nonneg hp hp' _ _
    · exact le_rfl

private theorem cliqueProb_le_one (n k M : ℕ) : cliqueProb n k M ≤ 1 := by
  classical
  unfold cliqueProb
  exact div_le_one_of_le₀ (by exact_mod_cast card_filter_le (graphsWithEdges n M) (HasClique k))
    (by positivity)

private theorem cliqueProb_add_density (n M : ℕ) (h : M ≤ (allEdges n).card) :
    cliqueProb n 3 M + density (allEdges n) (fun E => ¬ HasClique 3 E) M = 1 := by
  classical
  have hh : 0 < (graphsWithEdges n M).card :=
    card_pos.mpr (powersetCard_nonempty.mpr h)
  have hhr : (0 : ℝ) < (graphsWithEdges n M).card := by exact_mod_cast hh
  unfold cliqueProb density
  change ((graphsWithEdges n M).filter (HasClique 3)).card / (↑(graphsWithEdges n M).card : ℝ) +
    ((graphsWithEdges n M).filter (fun E => ¬ HasClique 3 E)).card /
      (↑(graphsWithEdges n M).card : ℝ) = 1
  rw [← add_div, ← Nat.cast_add, card_filter_add_card_filter_not, div_self hhr.ne']

private theorem enough_edges (t : ℕ) (ht : 3 ≤ t) :
    t ^ 7 + 1 ≤ (allEdges (t ^ 4)).card := by
  have h3 : 3 ≤ t ^ 3 := by
    have ht3 := Nat.pow_le_pow_left ht 3
    omega
  have h4 : 2 * t ^ 3 + 2 ≤ t ^ 4 := by
    have hv : 3 * t ^ 3 ≤ t ^ 4 := by
      rw [pow_succ t 3, mul_comm (t ^ 3) t]
      exact Nat.mul_le_mul_right _ ht
    omega
  have hmul := Nat.mul_le_mul_left (t ^ 4) (show 2 * t ^ 3 + 1 ≤ t ^ 4 - 1 by omega)
  have heq : t ^ 4 * (2 * t ^ 3 + 1) = 2 * t ^ 7 + t ^ 4 := by ring
  rw [heq] at hmul
  rw [card_allEdges, Nat.choose_two_right]
  omega

/-- At the selected edge count, a random graph is exponentially unlikely to miss every triangle. -/
private theorem triangle_failure_bound (t : ℕ) (ht : 3 ≤ t) :
    1 - cliqueProb (t ^ 4) 3 (t ^ 7) ≤ 2 * Real.exp (-(t : ℝ) / 32) := by
  classical
  let p : ℝ := 1 / (2 * (t : ℝ))
  have htR : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have htpos : (0 : ℝ) < t := by linarith
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := by
    unfold p
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hM : t ^ 7 ≤ (allEdges (t ^ 4)).card := (Nat.le_succ _).trans (enough_edges t ht)
  have hmean : ((allEdges (t ^ 4)).card : ℝ) * p ≤ (↑(t ^ 7 : ℕ) : ℝ) / 2 := by
    calc
      _ ≤ (t : ℝ) ^ 8 * p := by
        apply mul_le_mul_of_nonneg_right _ hp
        rw [card_allEdges, show (t : ℝ) ^ 8 = ((↑(t ^ 4 : ℕ) : ℝ) ^ 2) by push_cast; ring]
        exact_mod_cast Nat.choose_le_pow (t ^ 4) 2
      _ = _ := by
        push_cast
        unfold p
        field_simp
  have hD := density_le_mass hp hp' (allEdges (t ^ 4)) (fun E => ¬ HasClique 3 E)
    (fun {_ _} => noClique_downward) hM (by positivity) hmean
  have hT := triangle_free_mass (n := t ^ 4) hp hp'
  have hp3 : p ^ 3 ≤ 1 := pow_le_one₀ hp hp'
  have hExp : (1 - p ^ 3) ^ (t ^ 4 / 3) ≤ Real.exp (-(t : ℝ) / 32) := by
    calc
      _ ≤ Real.exp (-(p ^ 3)) ^ (t ^ 4 / 3) := by
        apply pow_le_pow_left₀ (sub_nonneg.mpr hp3)
        simpa only [neg_add_eq_sub] using Real.add_one_le_exp (-(p ^ 3))
      _ = Real.exp (-((↑(t ^ 4 / 3 : ℕ) : ℝ) * p ^ 3)) := by
        rw [← Real.exp_nat_mul, mul_neg]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have ht4 : 12 ≤ t ^ 4 := by
          have hv := Nat.pow_le_pow_left ht 4
          omega
        have hn : t ^ 4 ≤ 4 * (t ^ 4 / 3) := by omega
        have hnr' : (↑(t ^ 4 : ℕ) : ℝ) ≤ 4 * (↑(t ^ 4 / 3 : ℕ) : ℝ) := by
          exact_mod_cast hn
        have hnr : (t : ℝ) ^ 4 ≤ 4 * (↑(t ^ 4 / 3 : ℕ) : ℝ) := by simpa using hnr'
        have hpc : (t : ℝ) ^ 4 * p ^ 3 = (t : ℝ) / 8 := by
          unfold p
          field_simp
          ring
        have hh := mul_le_mul_of_nonneg_right hnr (pow_nonneg hp 3)
        rw [hpc, mul_assoc] at hh
        linarith
  have hsum := cliqueProb_add_density (t ^ 4) (t ^ 7) hM
  linarith

private theorem polynomial_counterexample (d n₀ : ℕ) : ∃ t : ℕ, 3 ≤ t ∧ n₀ ≤ t ^ 4 ∧
    2 * Real.exp (-(t : ℝ) / 32) < 1 / ((↑(t ^ 4 : ℕ) : ℝ) ^ d) := by
  let C : ℝ := 2 * (32 : ℝ) ^ (4 * d)
  have hC : 0 < C := by unfold C; positivity
  have hev := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (4 * d)).eventually_lt_const
    (show 0 < 1 / C by positivity)
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨u, hu⟩ := exists_nat_ge (32 * R)
  let t := max (max 3 n₀) u
  have ht : 3 ≤ t := (le_max_left 3 n₀).trans (le_max_left _ _)
  have hn : n₀ ≤ t := (le_max_right 3 n₀).trans (le_max_left _ _)
  have ht4 : t ≤ t ^ 4 := by
    simpa using Nat.pow_le_pow_right (show 0 < t by omega) (show 1 ≤ 4 by decide)
  have htu : u ≤ t := le_max_right _ _
  have htpos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hRt : R ≤ (t : ℝ) / 32 := by
    have htr : (u : ℝ) ≤ t := by exact_mod_cast htu
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 32)).2
    linarith
  refine ⟨t, ht, hn.trans ht4, ?_⟩
  rw [Nat.cast_pow, ← pow_mul (t : ℝ) 4 d, lt_div_iff₀ (pow_pos htpos _)]
  have hscale :
      2 * Real.exp (-(t : ℝ) / 32) * (t : ℝ) ^ (4 * d) =
        C * (((t : ℝ) / 32) ^ (4 * d) * Real.exp (-((t : ℝ) / 32))) := by
    rw [neg_div, div_pow]
    unfold C
    have hp : (32 : ℝ) ^ (4 * d) ≠ 0 := by positivity
    field_simp
  rw [hscale]
  calc
    _ < C * (1 / C) := mul_lt_mul_of_pos_left (hR _ hRt) hC
    _ = 1 := by field_simp

end OMA.MO11118

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_11118.main) := by
  intro h
  obtain ⟨d, n₀, hd⟩ := h 3 (by decide) (7 / 4) (by norm_num) (by norm_num)
  obtain ⟨t, ht, hn, hsmall⟩ := OMA.MO11118.polynomial_counterexample d n₀
  have ht7 : 3 * (3 + 1) / 2 ≤ t ^ 7 := by
    have hp := Nat.pow_le_pow_left ht 7
    omega
  have hc : (↑(t ^ 7 : ℕ) : ℝ) ≤ (↑(t ^ 4 : ℕ) : ℝ) ^ (7 / 4 : ℝ) := by
    apply le_of_eq
    push_cast
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (t : ℝ))]
    norm_num
  have hfailure := OMA.MO11118.triangle_failure_bound t ht
  have hnext := OMA.MO11118.cliqueProb_le_one (t ^ 4) 3 (t ^ 7 + 1)
  have hclaim := hd (t ^ 4) (t ^ 7) hn ht7 hc
  linarith
