import OMAStatements.S_mo_151567
import Mathlib

/-!
# Symmetry orders in Miller's binary Golay code experiment

Victor S. Miller, MathOverflow 151567 (2013).
https://mathoverflow.net/questions/151567/certain-subgroup-of-automorphism-groups-of-binary-codes
Credit: @sarveshkapre, with AI assistance.

For a general binary generator, count matching column fibers for each row permutation.
Characterize the information set selected by left-to-right Gaussian elimination using
fundamental circuit precedences. In the length-23 Golay example, averaging continuation
values gives the exact mass on each pivot-set orbit. Explicit coordinate transformations
verify every transition. At each of the three terminal bases, identify the full reduced
row set and compute its stabilizer by successively fixing coordinates. Integer overlap
counts restrict each orbit and explicit permutations realize each allowed image.

Miller already reported examples of orders 20 and 660. Conway and Sloane,
“Orbit and Coset Analysis of the Golay and Related Codes”, section III, give
background on the classical subset orbits. The calculation below derives the
weights under the uniform law on all 23! labeled column orders.
-/


namespace GolayProgress
open OMA.S_mo_151567

/-- At every scan position, the pivot columns already encountered span all the columns
already encountered. This applies to every binary matrix, including deficient ones. -/
theorem prefix_span {k n : ℕ} (M : Gen k n) (π : Equiv.Perm (Fin n)) (s : ℕ) :
    colSpan M {i | (π.symm i).val < s} =
    colSpan M {i | i ∈ pivots M π ∧ (π.symm i).val < s} := by
  classical
  let V := colSpan M {i | i ∈ pivots M π ∧ (π.symm i).val < s}
  have covers : ∀ (t : ℕ) (i : Fin n), (π.symm i).val = t → t < s → col M i ∈ V := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro i hi hts
      by_cases hp : i ∈ pivots M π
      · exact Submodule.subset_span ⟨i, ⟨hp, hi ▸ hts⟩, rfl⟩
      · have hc : col M i ∈ colSpan M {j | π.symm j < π.symm i} := by
          simpa [pivots] using hp
        have le : colSpan M {j | π.symm j < π.symm i} ≤ V := by
          apply Submodule.span_le.mpr
          rintro _ ⟨j, hj, rfl⟩
          have hjt : (π.symm j).val < t := hi ▸ (show (π.symm j).val < (π.symm i).val from hj)
          exact ih _ hjt j rfl (lt_trans hjt hts)
        exact le hc
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact covers _ i rfl hi
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.subset_span ⟨i, hi.2, rfl⟩


/-- The fundamental-circuit order constraints at a proposed basis. -/
def precedes {k n : ℕ} (M : Gen k n) (π : Equiv.Perm (Fin n)) (B : Finset (Fin n)) : Prop :=
  ∀ j ∉ B, ∀ b ∈ B, col M j ∉ colSpan M (↑(B.erase b) : Set (Fin n)) →
    π.symm b < π.symm j

theorem pivots_precede {k n : ℕ} (M : Gen k n) (π : Equiv.Perm (Fin n)) :
    precedes M π (pivots M π) := by
  classical
  intro j hj b hb essential
  by_contra! hlate
  have dep : col M j ∈ colSpan M {i | π.symm i < π.symm j} := by simpa [pivots] using hj
  rw [show colSpan M {i | π.symm i < π.symm j} =
      colSpan M {i | i ∈ pivots M π ∧ (π.symm i).val < (π.symm j).val} from
      prefix_span M π (π.symm j).val] at dep
  apply essential
  apply Submodule.span_mono (Set.image_mono ?_) dep
  intro i hi
  exact Finset.mem_erase.mpr ⟨fun h => (not_lt_of_ge hlate) (h ▸ hi.2), hi.1⟩

/-- Testing dependence on a subset of an information set amounts to testing which
coordinates of the representation in that basis can be nonzero. -/
theorem mem_basis_span {k n : ℕ} (M : Gen k n) (B : Finset (Fin n))
    (e : Module.Basis B (ZMod 2) (Fin k → ZMod 2))
    (he : ∀ b : B, e b = col M b) (S : Set (Fin n)) (hS : S ⊆ (B : Set (Fin n)))
    (v : Fin k → ZMod 2) :
    v ∈ colSpan M S ↔ ∀ b ∈ (e.repr v).support, (b : Fin n) ∈ S := by
  have eq : col M '' S = e '' {b : B | (b : Fin n) ∈ S} := by
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hS hj⟩, hj, he _⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, hb, (he _).symm⟩
  unfold colSpan
  rw [eq, e.mem_span_image]
  rfl

theorem chosen_iff_precedes {k n : ℕ} (M : Gen k n) (π : Equiv.Perm (Fin n))
    (B : Finset (Fin n)) (hB : B ∈ infoSets M) :
    pivots M π = B ↔ precedes M π B := by
  classical
  constructor
  · rintro rfl
    exact pivots_precede M π
  intro h
  obtain ⟨hc, hs⟩ : B.card = k ∧ colSpan M (B : Set (Fin n)) = ⊤ := by
    simpa [infoSets] using hB
  let f : B → Fin k → ZMod 2 := fun b => col M b
  have hr : Set.range f = col M '' (B : Set (Fin n)) := by
    ext v
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b, b.property, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨b, hb⟩, rfl⟩
  have hs' : ⊤ ≤ Submodule.span (ZMod 2) (Set.range f) := by rw [hr]; exact hs.ge
  have hc' : Fintype.card B = Module.finrank (ZMod 2) (Fin k → ZMod 2) := by simpa using hc
  let e := basisOfTopLeSpanOfCardEqFinrank f hs' hc'
  have he (b : B) : e b = col M b := congrFun (coe_basisOfTopLeSpanOfCardEqFinrank f hs' hc') b
  have dep (j : Fin n) (hj : j ∉ B) :
      col M j ∈ colSpan M {i | i ∈ B ∧ π.symm i < π.symm j} := by
    apply (mem_basis_span M B e he _ (fun _ hi => hi.1) _).mpr
    intro b hb
    refine ⟨b.property, h j hj b b.property ?_⟩
    intro hin
    have hb' := (mem_basis_span M B e he (↑(B.erase (b : Fin n)) : Set (Fin n))
      (Finset.erase_subset _ _) _).mp hin b hb
    exact (Finset.notMem_erase _ _) hb'
  ext j
  by_cases hj : j ∈ B
  · have hx : col M j ∉ colSpan M (↑(B.erase j) : Set (Fin n)) := by
      let b : B := ⟨j, hj⟩
      intro hin
      have hb : b ∈ (e.repr (col M j)).support := by
        rw [← show e b = col M j from he b, e.repr_self]
        simp
      exact (Finset.notMem_erase _ _) ((mem_basis_span M B e he _ (Finset.erase_subset _ _) _).mp hin b hb)
    have le : colSpan M {i | π.symm i < π.symm j} ≤ colSpan M (↑(B.erase j) : Set (Fin n)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      by_cases hbi : i ∈ B
      · exact Submodule.subset_span ⟨i, Finset.mem_erase.mpr ⟨fun eq => (ne_of_lt (show π.symm i < π.symm j from hi)) (congrArg π.symm eq), hbi⟩, rfl⟩
      · apply Submodule.span_mono (Set.image_mono ?_) (dep i hbi)
        intro b hb
        exact Finset.mem_erase.mpr ⟨fun eq => (ne_of_lt (lt_trans hb.2 hi)) (congrArg π.symm eq), hb.1⟩
    simpa [pivots, hj] using (show col M j ∉ colSpan M {i | π.symm i < π.symm j} from fun hin => hx (le hin))
  · have hin : col M j ∈ colSpan M {i | π.symm i < π.symm j} := by
      apply Submodule.span_mono (Set.image_mono ?_) (dep j hj)
      exact fun _ hi => hi.2
    simp [pivots, hj, hin]


theorem pivot_independent {k n : ℕ} (M : Gen k n) (π : Equiv.Perm (Fin n)) :
    LinearIndepOn (ZMod 2) (col M) (↑(pivots M π) : Set (Fin n)) := by
  classical
  let S (t : ℕ) : Set (Fin n) := {j | j ∈ pivots M π ∧ (π.symm j).val < t}
  have step : ∀ t, LinearIndepOn (ZMod 2) (col M) (S t) := by
    intro t
    induction t with
    | zero => simp [S]
    | succ t ih =>
      by_cases ht : t < n
      · let j := π ⟨t, ht⟩
        have hj : (π.symm j).val = t := by simp [j]
        have unique : ∀ i : Fin n, (π.symm i).val = t → i = j := by
          intro i hi
          exact π.symm.injective (Fin.ext (hi.trans hj.symm))
        by_cases hp : j ∈ pivots M π
        · have eq : S (t+1) = insert j (S t) := by
            ext i
            simp only [S, Set.mem_ofPred_eq, Set.mem_insert_iff]
            constructor
            · rintro ⟨hi, hr⟩
              by_cases hl : (π.symm i).val < t
              · exact Or.inr ⟨hi, hl⟩
              · exact Or.inl (unique i (by omega))
            · rintro (rfl | ⟨hi, hr⟩)
              · exact ⟨hp, by omega⟩
              · exact ⟨hi, by omega⟩
          rw [eq, linearIndepOn_insert (show j ∉ S t from fun h => (Nat.lt_irrefl t) (hj ▸ h.2))]
          refine ⟨ih, ?_⟩
          have hn : col M j ∉ colSpan M {i | π.symm i < π.symm j} := by simpa [pivots] using hp
          intro hm
          apply hn
          apply Submodule.span_mono (Set.image_mono ?_) hm
          exact fun i hi => (show (π.symm i).val < (π.symm j).val from hj ▸ hi.2)
        · have eq : S (t+1) = S t := by
            ext i
            simp only [S, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨hi, hr⟩
              exact ⟨hi, by
                by_contra! he
                exact hp ((unique i (by omega)) ▸ hi)⟩
            · exact fun hi => ⟨hi.1, Nat.lt_succ_of_lt hi.2⟩
          rwa [eq]
      · have eq : S (t+1) = S t := by
          ext i
          have hi := (π.symm i).isLt
          exact ⟨fun a => ⟨a.1, lt_of_lt_of_le hi (Nat.le_of_not_gt ht)⟩,
            fun a => ⟨a.1, Nat.lt_succ_of_lt a.2⟩⟩
        rwa [eq]
  exact (step n).mono (fun i hi => ⟨hi, (π.symm i).isLt⟩)

theorem pivots_info {k n : ℕ} (M : Gen k n) (π : Equiv.Perm (Fin n))
    (hM : LinearIndependent (ZMod 2) M) : pivots M π ∈ infoSets M := by
  classical
  let B := pivots M π
  have hr : M.rank = k := by simpa using (LinearIndependent.rank_matrix (M := M) hM)
  have allSpan : colSpan M Set.univ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    unfold colSpan
    rw [Set.image_univ]
    change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range M.col)) = _
    rw [← M.rank_eq_finrank_span_cols, hr]
    simp
  have hs : colSpan M (B : Set (Fin n)) = ⊤ := by
    have hall : {i : Fin n | (π.symm i).val < n} = Set.univ :=
      Set.eq_univ_of_forall fun i => (π.symm i).isLt
    have hB : {i : Fin n | i ∈ pivots M π ∧ (π.symm i).val < n} = (B : Set (Fin n)) := by
      ext i
      simp [B]
    simpa only [hall, hB, allSpan] using (prefix_span M π n).symm
  let f : B → Fin k → ZMod 2 := fun b => col M b
  have hi : LinearIndependent (ZMod 2) f := pivot_independent M π
  have hf : Set.range f = col M '' (B : Set (Fin n)) := by
    ext v
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b, b.property, rfl⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨⟨b,hb⟩,rfl⟩
  have hsf : Submodule.span (ZMod 2) (Set.range f) = ⊤ := by rw [hf]; exact hs
  have hc : B.card = k := by
    have hcard := linearIndependent_iff_card_eq_finrank_span.mp hi
    change Fintype.card B = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range f)) at hcard
    rw [hsf] at hcard
    simpa using hcard
  simpa [infoSets, B] using And.intro hc hs

/-- The full random-RREF histogram, for every rank-full binary generator. -/
theorem frequency_eq {k n : ℕ} (M : Gen k n) (hM : LinearIndependent (ZMod 2) M) (t : ℕ) :
    frequency M t =
      ∑ B ∈ (infoSets M).filter (fun B => basisOrder M B = t), extensionCount M B := by
  classical
  let T := (infoSets M).filter (fun B => basisOrder M B = t)
  have extCount (B : Finset (Fin n)) (hB : B ∈ T) :
      extensionCount M B = (Finset.univ.filter (fun π => pivots M π = B)).card := by
    apply congrArg Finset.card
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (chosen_iff_precedes M π B (Finset.mem_filter.mp hB).1).symm
  change _ = ∑ B ∈ T, _
  rw [Finset.sum_congr rfl extCount, Finset.sum_card_fiberwise_eq_card_filter]
  unfold frequency
  apply congrArg Finset.card
  ext π
  simp [T, pivots_info M π hM]

end GolayProgress

namespace GolaySymmetries
open OMA.S_mo_151567
open scoped BigOperators
noncomputable section
local instance classicalProp (p : Prop) : Decidable p := Classical.propDecidable p

/-- A coordinate permutation respecting the labels f and g is exactly a choice of
a bijection on each label class. Empty classes and repeated columns are allowed. -/
private def split {α γ : Type*} (f g : α → γ) :
    {p : Equiv.Perm α // ∀ i, g (p i) = f i} ≃
      (∀ v, {i // f i = v} ≃ {i // g i = v}) where
  toFun p v :=
    { toFun := fun i => ⟨p.val i.val, (p.property i.val).trans i.property⟩
      invFun := fun i => ⟨p.val.symm i.val, by
        rw [← p.property (p.val.symm i.val), p.val.apply_symm_apply]; exact i.property⟩
      left_inv := fun i => Subtype.ext (p.val.symm_apply_apply i.val)
      right_inv := fun i => Subtype.ext (p.val.apply_symm_apply i.val) }
  invFun e := ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩
  left_inv p := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rfl
  right_inv e := by
    funext v
    apply Equiv.ext
    rintro ⟨i, rfl⟩
    rfl

private theorem count_lifts {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq γ]
    (f g : α → γ) :
    Fintype.card {p : Equiv.Perm α // ∀ i, g (p i) = f i} =
    if ∀ v, Fintype.card {i // f i = v} = Fintype.card {i // g i = v} then
      ∏ v, (Fintype.card {i // f i = v}).factorial else 0 := by
  classical
  rw [Fintype.card_congr (split f g), Fintype.card_pi]
  split_ifs with h
  · exact Finset.prod_congr rfl fun v _ =>
      Fintype.card_equiv (Fintype.equivOfCardEq (h v))
  · push Not at h
    obtain ⟨v,hv⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun e => hv (Fintype.card_congr e)⟩

theorem fixed_order {k n : ℕ} (M : Gen k n) : fixedOrder M = fromMultiplicities M := by
  classical
  let good (s : Equiv.Perm (Fin k)) (p : Equiv.Perm (Fin n)) :=
    ∀ i j, M (s i) (p j) = M i j
  let preserves (s : Equiv.Perm (Fin k)) :=
    ∀ v, OMA.S_mo_151567.multiplicity M (v ∘ s) = OMA.S_mo_151567.multiplicity M v
  let weight := ∏ v : Fin k → ZMod 2, (OMA.S_mo_151567.multiplicity M v).factorial
  have per (s : Equiv.Perm (Fin k)) :
      Fintype.card {p // good s p} = if preserves s then weight else 0 := by
    let f := col M
    let g := fun j => col M j ∘ s
    have eq : (fun p => good s p) = (fun p => ∀ j, g (p j) = f j) := by
      funext p
      apply propext
      exact ⟨fun h j => funext fun i => h i j, fun h i j => congrFun (h j) i⟩
    have cf (v : Fin k → ZMod 2) : Fintype.card {j // f j = v} = OMA.S_mo_151567.multiplicity M v := by
      simp [f, OMA.S_mo_151567.multiplicity, Fintype.card_subtype]
    have cg (v : Fin k → ZMod 2) :
        Fintype.card {j // g j = v} = OMA.S_mo_151567.multiplicity M (v ∘ s.symm) := by
      have iff (j : Fin n) : g j = v ↔ col M j = v ∘ s.symm := by
        constructor
        · intro h
          funext i
          simpa [g, Function.comp_def] using congrFun h (s.symm i)
        · intro h
          funext i
          simpa [g, Function.comp_def] using congrFun h (s i)
      simp [Fintype.card_subtype, OMA.S_mo_151567.multiplicity, iff]
    change Fintype.card (Subtype (fun p => good s p)) = _
    rw [Fintype.card_congr (Equiv.subtypeEquivProp eq)]
    have hl := count_lifts f g
    simp only [← Nat.card_eq_fintype_card] at hl cf cg ⊢
    simp_rw [cf, cg] at hl
    have same : (∀ v, OMA.S_mo_151567.multiplicity M v = OMA.S_mo_151567.multiplicity M (v ∘ s.symm)) ↔ preserves s := by
      constructor
      · intro h v
        simpa [Function.comp_def] using h (v ∘ s)
      · intro h v
        simpa [Function.comp_def] using h (v ∘ s.symm)
    simpa only [if_congr same rfl rfl] using hl
  change _ = weight * (Finset.univ.filter preserves).card
  have c : fixedOrder M = Fintype.card {p : Equiv.Perm (Fin k) × Equiv.Perm (Fin n) // good p.1 p.2} := by
    simp [fixedOrder, good, Fintype.card_subtype]
  rw [c, Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype good), Fintype.card_sigma]
  simp_rw [per]
  rw [← Finset.sum_filter]
  simp [Nat.mul_comm]

end
end GolaySymmetries

namespace GolayProgress
open OMA.S_mo_151567

/-- The full general-matrix clause is closed. The premise is exactly the remaining
numerical law for the punctured Golay code. -/
theorem suffice_golay
    (numeric : ∀ t, (frequency golay t : ℚ) / (Nat.factorial 23 : ℚ) =
      if t = 20 then 957 / 1292 else if t = 60 then 2137 / 9044 else
      if t = 660 then 52 / 2261 else 0) : type_of% @OMA.S_mo_151567.main :=
  ⟨fun M hM => ⟨GolaySymmetries.fixed_order M, frequency_eq M hM⟩, numeric⟩

end GolayProgress

namespace GolaySampling
open OMA.S_mo_151567
open scoped BigOperators
noncomputable section

/-- The original statement's pivots already encountered strictly before slot r. -/
def before {k n : ℕ} (M : Gen k n) (π : Equiv.Perm (Fin n)) (r : ℕ) :=
  (pivots M π).filter fun j => (π.symm j).val < r

/-- Eligible columns strictly enlarge the span of the current pivot set. -/
def eligible {k n : ℕ} (M : Gen k n) (B : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j => col M j ∉ colSpan M (B : Set (Fin n))

theorem before_span {k n : ℕ} (M : Gen k n) (π : Equiv.Perm (Fin n)) (r : ℕ) :
    colSpan M (↑(before M π r) : Set (Fin n)) = colSpan M {j | (π.symm j).val < r} := by
  convert (GolayProgress.prefix_span M π r).symm using 2
  ext i
  simp [before]

@[simp] theorem before_zero {k n} (M : Gen k n) (π : Equiv.Perm (Fin n)) :
    before M π 0 = ∅ := by simp [before]
@[simp] theorem before_end {k n} (M : Gen k n) (π : Equiv.Perm (Fin n)) :
    before M π n = pivots M π := by ext j; simp [before]

theorem advance {k n} (M : Gen k n) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    before M π (i.val + 1) =
      if π i ∈ eligible M (before M π i.val) then insert (π i) (before M π i.val)
      else before M π i.val := by
  classical
  have eligible_iff : π i ∈ eligible M (before M π i.val) ↔ π i ∈ pivots M π := by
    simp [eligible, pivots, before_span]
  rw [if_congr eligible_iff rfl rfl]
  split_ifs with hx
  · ext j
    simp only [before, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hj, ht⟩
      by_cases earlier : (π.symm j).val < i.val
      · exact Or.inr ⟨hj, earlier⟩
      · exact Or.inl (by have he : π.symm j = i := Fin.ext (by omega); simpa using congrArg π he)
    · rintro (rfl | ⟨hj,ht⟩)
      · simpa using hx
      · exact ⟨hj, Nat.lt_succ_of_lt ht⟩
  · ext j
    simp only [before, Finset.mem_filter]
    constructor
    · rintro ⟨hj,ht⟩
      refine ⟨hj, ?_⟩
      by_contra! hlate
      have he : π.symm j = i := Fin.ext (by omega)
      exact hx ((show j = π i by simpa using congrArg π he) ▸ hj)
    · exact fun h => ⟨h.1, Nat.lt_succ_of_lt h.2⟩

theorem prefix_invariant {k n} (M : Gen k n) (π ρ : Equiv.Perm (Fin n)) (r : ℕ)
    (hr : r ≤ n) (h : ∀ i : Fin n, i.val < r → π i = ρ i) :
    before M π r = before M ρ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    let i : Fin n := ⟨r, by omega⟩
    have old := ih (by omega) (fun j hj => h j (Nat.lt_succ_of_lt hj))
    change before M π (i.val+1) = before M ρ (i.val+1)
    rw [advance, advance, h i (Nat.lt_succ_self r), show before M π i.val = before M ρ i.val from old]

def gain {k n} (M : Gen k n) (w : Finset (Fin n) → ℚ) (B : Finset (Fin n)) (j : Fin n) :=
  if j ∈ eligible M B then w (insert j B) - w B else 0

/-- Mean value equation in the original column labels. -/
def balancedAt {k n} (M : Gen k n) (w : Finset (Fin n) → ℚ) (B : Finset (Fin n)) : Prop :=
  (∑ j ∈ eligible M B, w (insert j B)) = ((eligible M B).card : ℚ) * w B

private theorem gains_zero {k n} (M : Gen k n) (w : Finset (Fin n) → ℚ) (B : Finset (Fin n))
    (h : balancedAt M w B) : (∑ j, gain M w B j) = 0 := by
  classical
  simpa [gain, ← Finset.sum_filter, Finset.sum_sub_distrib, balancedAt,
    Finset.sum_const, nsmul_eq_mul, sub_eq_zero] using h

private theorem seen_gain {k n} (M : Gen k n) (w : Finset (Fin n) → ℚ)
    (π : Equiv.Perm (Fin n)) {i j : Fin n} (hji : j < i) :
    gain M w (before M π i.val) (π j) = 0 := by
  have hmem : col M (π j) ∈ colSpan M (↑(before M π i.val) : Set (Fin n)) := by
    rw [before_span]
    exact Submodule.subset_span ⟨π j, by simpa using hji, rfl⟩
  simp [gain,eligible,hmem]

private theorem gain_sum_same {k n} (M : Gen k n) (w : Finset (Fin n) → ℚ)
    (i j : Fin n) (hij : i ≤ j) :
    (∑ π : Equiv.Perm (Fin n), gain M w (before M π i.val) (π j)) =
    ∑ π : Equiv.Perm (Fin n), gain M w (before M π i.val) (π i) := by
  classical
  let sw := Equiv.swap i j
  let T : Equiv.Perm (Equiv.Perm (Fin n)) :=
    {toFun := fun π => sw.trans π
     invFun := fun π => sw.trans π
     left_inv := fun π => Equiv.ext fun x => congrArg π (Equiv.swap_apply_self _ _ _)
     right_inv := fun π => Equiv.ext fun x => congrArg π (Equiv.swap_apply_self _ _ _)}
  let f (π : Equiv.Perm (Fin n)) := gain M w (before M π i.val) (π j)
  calc
    _ = ∑ π, f (T π) := (Equiv.sum_comp T f).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro π _
      have hp : before M (T π) i.val = before M π i.val := by
        apply prefix_invariant _ _ _ _ i.isLt.le
        intro v hv
        change π (Equiv.swap i j v) = π v
        rw [Equiv.swap_apply_of_ne_of_ne (ne_of_lt (show v < i from hv))
            (ne_of_lt (lt_of_lt_of_le (show v < i from hv) hij))]
      change gain M w (before M (T π) i.val) (π (Equiv.swap i j j)) = _
      rw [hp, Equiv.swap_apply_right]

theorem mean_step {k n} (M : Gen k n) (w : Finset (Fin n) → ℚ) (i : Fin n)
    (h : ∀ π, balancedAt M w (before M π i.val)) :
    (∑ π : Equiv.Perm (Fin n), w (before M π (i.val+1))) =
    ∑ π : Equiv.Perm (Fin n), w (before M π i.val) := by
  classical
  let tail := Finset.univ.filter (fun j : Fin n => i ≤ j)
  let g (π : Equiv.Perm (Fin n)) (j : Fin n) := gain M w (before M π i.val) (π j)
  have zero (π : Equiv.Perm (Fin n)) : ∑ j ∈ tail, g π j = 0 := by
    calc
      _ = ∑ j, g π j := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ ht
        apply seen_gain
        simpa [tail] using ht
      _ = ∑ j, gain M w (before M π i.val) j :=
        Equiv.sum_comp π (gain M w (before M π i.val))
      _ = 0 := gains_zero M w _ (h π)
  have vanish : (tail.card : ℚ) * (∑ π, g π i) = 0 := by
    calc
      _ = ∑ j ∈ tail, ∑ π, g π i := by simp
      _ = ∑ j ∈ tail, ∑ π, g π j := by
        apply Finset.sum_congr rfl
        intro j hj
        exact (gain_sum_same M w i j (Finset.mem_filter.mp hj).2).symm
      _ = ∑ π, ∑ j ∈ tail, g π j := Finset.sum_comm
      _ = 0 := by simp [zero]
  have htail : (tail.card : ℚ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr (show tail.Nonempty from ⟨i, by simp [tail]⟩)
  have hg := (mul_eq_zero.mp vanish).resolve_left htail
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  convert hg using 1
  apply Finset.sum_congr rfl
  intro π _
  rw [advance]
  by_cases he : π i ∈ eligible M (before M π i.val) <;> simp [g, gain, he]

/-- The averaging equations compute the catalog frequency from the empty state. -/
theorem original_frequency {k n} (M : Gen k n) (w : Finset (Fin n) → ℚ) (t : ℕ)
    (h : ∀ (π : Equiv.Perm (Fin n)) (i : Fin n), balancedAt M w (before M π i.val))
    (hleaf : ∀ π, w (pivots M π) = if basisOrder M (pivots M π) = t then 1 else 0) :
    (frequency M t : ℚ) / (Nat.factorial n : ℚ) = w ∅ := by
  classical
  have total (r : ℕ) (hr : r ≤ n) :
      (∑ π : Equiv.Perm (Fin n), w (before M π r)) = (Nat.factorial n : ℚ) * w ∅ := by
    induction r with
    | zero => simp [Fintype.card_perm]
    | succ r ih =>
      exact (mean_step M w (⟨r, by omega⟩ : Fin n) (fun π => h π _)).trans (ih (by omega))
  have full := total n le_rfl
  simp only [before_end, hleaf] at full
  have hf : (frequency M t : ℚ) = (Nat.factorial n : ℚ) * w ∅ := by
    simpa [frequency, ← Finset.sum_filter] using full
  apply (div_eq_iff (by positivity : (Nat.factorial n : ℚ) ≠ 0)).mpr
  simpa [mul_comm] using hf

end
end GolaySampling

namespace GolaySampling
open OMA.S_mo_151567
open scoped BigOperators
noncomputable section

/-- The continuation probability with at most r further independent columns. -/
def remaining {k n : ℕ} (M : Gen k n) (t : ℕ) : ℕ → Finset (Fin n) → ℚ
  | 0, B => if basisOrder M B = t then 1 else 0
  | r+1, B =>
    if (eligible M B).Nonempty then
      (∑ j ∈ eligible M B, remaining M t r (insert j B)) / (eligible M B).card
    else if basisOrder M B = t then 1 else 0

def continuation {k n : ℕ} (M : Gen k n) (t : ℕ) (B : Finset (Fin n)) : ℚ :=
  remaining M t (n - B.card) B

theorem disjoint_eligible {k n} (M : Gen k n) (B : Finset (Fin n)) {j : Fin n}
    (h : j ∈ eligible M B) : j ∉ B := by
  classical
  have hj : col M j ∉ colSpan M (B : Set (Fin n)) := (Finset.mem_filter.mp h).2
  exact fun hb => hj (Submodule.subset_span ⟨j, hb, rfl⟩)

theorem balanced_continuation {k n} (M : Gen k n) (t : ℕ) (B : Finset (Fin n)) :
    balancedAt M (continuation M t) B := by
  classical
  by_cases h : (eligible M B).Nonempty
  · obtain ⟨j,hj⟩ := h
    have hne : (eligible M B).Nonempty := ⟨j,hj⟩
    have small : B.card < n := by
      have hcard := Finset.card_le_univ (insert j B)
      simpa [Finset.card_insert_of_notMem (disjoint_eligible M B hj)] using hcard
    obtain ⟨r, hr⟩ : ∃ r, n - B.card = r+1 := ⟨n - B.card - 1, by omega⟩
    let E := eligible M B
    have he : (E.card : ℚ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hne
    unfold balancedAt
    conv_rhs => rw [continuation, hr, remaining, if_pos hne]
    rw [mul_div_cancel₀ _ he]
    apply Finset.sum_congr rfl
    intro j hj
    unfold continuation
    rw [Finset.card_insert_of_notMem (disjoint_eligible M B hj)]
    congr 1 <;> omega
  · simp [balancedAt, Finset.not_nonempty_iff_eq_empty.mp h]

theorem terminal_continuation {k n} (M : Gen k n) (t : ℕ) (B : Finset (Fin n))
    (he : eligible M B = ∅) :
    continuation M t B = if basisOrder M B = t then 1 else 0 := by
  unfold continuation
  cases n - B.card <;> simp [remaining, he]

theorem pivots_closed {k n} (M : Gen k n) (π : Equiv.Perm (Fin n)) :
    eligible M (pivots M π) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  have dep : col M j ∉ colSpan M (↑(pivots M π) : Set (Fin n)) := (Finset.mem_filter.mp hj).2
  rw [← before_end M π, before_span] at dep
  exact dep (Submodule.subset_span ⟨j, (π.symm j).isLt, rfl⟩)

theorem frequency_eq_continuation {k n} (M : Gen k n) (t : ℕ) :
    (frequency M t : ℚ) / (Nat.factorial n : ℚ) = continuation M t ∅ :=
  original_frequency M _ t (fun _ _ => balanced_continuation M t _)
    (fun π => terminal_continuation M t _ (pivots_closed M π))

/-- A relabeling preserves the available columns and the final permutation count. -/
structure Symmetry {k n : ℕ} (M : Gen k n) (σ : Equiv.Perm (Fin n)) : Prop where
  eligible_map : ∀ B, eligible M (B.map σ.toEmbedding) = (eligible M B).map σ.toEmbedding
  order_map : ∀ B, basisOrder M (B.map σ.toEmbedding) = basisOrder M B

theorem continuation_map {k n} (M : Gen k n) (t : ℕ) (σ : Equiv.Perm (Fin n))
    (hs : Symmetry M σ) (B : Finset (Fin n)) :
    continuation M t (B.map σ.toEmbedding) = continuation M t B := by
  have eqv (r : ℕ) (A : Finset (Fin n)) :
      remaining M t r (A.map σ.toEmbedding) = remaining M t r A := by
    induction r generalizing A with
    | zero => simp [remaining, hs.order_map]
    | succ r ih =>
      simp only [remaining, hs.eligible_map, Finset.map_nonempty, Finset.card_map, hs.order_map]
      split_ifs <;> try rfl
      rw [Finset.sum_map]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      simpa only [Finset.map_insert] using ih (insert j A)
  simpa [continuation] using eqv (n - B.card) B

end
end GolaySampling

namespace GolayFinite

/-- Coordinate bitmasks of the twelve generator rows are 3189 shifted left by 0..11. -/
def coefficient (j : Nat) : Nat :=
  (List.range 12).foldl (fun x i => if (3189 <<< i).testBit j then x + 2^i else x) 0

def reduceVec (pivots : List Nat) (v : Nat) : Nat :=
  pivots.foldl (fun u r => min u (u ^^^ r)) v

def insertPivot (x : Nat) : List Nat → List Nat
  | [] => [x]
  | p :: ps => if p < x then x :: p :: ps else p :: insertPivot x ps

def basis (mask : Nat) : List Nat :=
  (List.range 23).foldl (fun p j =>
    if mask.testBit j then
      let x := reduceVec p (coefficient j)
      if x = 0 then p else insertPivot x p
    else p) []

def nextColumns (mask : Nat) : List Nat :=
  let bs := basis mask
  (List.range 23).filter (fun j => reduceVec bs (coefficient j) != 0)

structure Edge where
  col : Nat
  dest : Nat
  word : Nat
  deriving DecidableEq

def row0 : List Edge := [⟨0,1,1⟩, ⟨1,1,2⟩, ⟨2,1,4⟩, ⟨3,1,8⟩, ⟨4,1,16⟩, ⟨5,1,32⟩, ⟨6,1,39⟩, ⟨7,1,78⟩, ⟨8,1,79⟩, ⟨9,1,19⟩, ⟨10,1,37⟩, ⟨11,1,74⟩, ⟨12,1,17⟩, ⟨13,1,34⟩, ⟨14,1,68⟩, ⟨15,1,136⟩, ⟨16,1,9⟩, ⟨17,1,18⟩, ⟨18,1,36⟩, ⟨19,1,72⟩, ⟨20,1,144⟩, ⟨21,1,145⟩, ⟨22,1,149⟩]

def row1 : List Edge := [⟨1,3,1⟩, ⟨2,3,1281⟩, ⟨3,3,605⟩, ⟨4,3,302⟩, ⟨5,3,324⟩, ⟨6,3,1132⟩, ⟨7,3,174⟩, ⟨8,3,640⟩, ⟨9,3,1161⟩, ⟨10,3,182⟩, ⟨11,3,170⟩, ⟨12,3,1211⟩, ⟨13,3,178⟩, ⟨14,3,613⟩, ⟨15,3,306⟩, ⟨16,3,580⟩, ⟨17,3,349⟩, ⟨18,3,357⟩, ⟨19,3,628⟩, ⟨20,3,1348⟩, ⟨21,3,1140⟩, ⟨22,3,298⟩]

def row2 : List Edge := [⟨2,7,1⟩, ⟨3,7,3668⟩, ⟨4,7,1838⟩, ⟨5,7,596⟩, ⟨6,7,15⟩, ⟨7,7,1459⟩, ⟨8,7,31⟩, ⟨9,7,7⟩, ⟨10,7,950⟩, ⟨11,7,364⟩, ⟨12,7,340⟩, ⟨13,7,681⟩, ⟨14,7,1644⟩, ⟨15,7,7448⟩, ⟨16,7,3⟩, ⟨17,7,2919⟩, ⟨18,7,1363⟩, ⟨19,7,3289⟩, ⟨20,7,4920⟩, ⟨21,7,2696⟩, ⟨22,7,729⟩]

def row3 : List Edge := [⟨3,15,1⟩, ⟨4,15,7606⟩, ⟨5,15,1193⟩, ⟨6,15,4405⟩, ⟨7,15,1459⟩, ⟨8,15,7691⟩, ⟨9,15,1458⟩, ⟨10,15,10395⟩, ⟨11,15,11536⟩, ⟨12,15,2483⟩, ⟨13,15,946⟩, ⟨14,15,15021⟩, ⟨15,15,6691⟩, ⟨16,15,15383⟩, ⟨17,15,46146⟩, ⟨18,15,16490⟩, ⟨19,15,3275⟩, ⟨20,15,12704⟩, ⟨21,15,10786⟩, ⟨22,15,853⟩]

def row4 : List Edge := [⟨4,31,1⟩, ⟨5,47,1⟩, ⟨6,31,2357⟩, ⟨7,31,70088⟩, ⟨8,31,127313⟩, ⟨9,31,13801⟩, ⟨10,31,89165⟩, ⟨11,31,11536⟩, ⟨12,31,6482⟩, ⟨13,31,19601⟩, ⟨14,47,13690⟩, ⟨15,31,43764⟩, ⟨16,31,46038⟩, ⟨17,47,5851⟩, ⟨18,31,22081⟩, ⟨19,31,3275⟩, ⟨20,31,36389⟩, ⟨21,31,5851⟩, ⟨22,31,853⟩]

def row5 : List Edge := [⟨5,63,1⟩, ⟨6,63,22833⟩, ⟨7,159,1⟩, ⟨8,63,96749⟩, ⟨9,63,46408⟩, ⟨10,159,39962⟩, ⟨11,63,25613⟩, ⟨12,159,6482⟩, ⟨13,63,49256⟩, ⟨14,63,21056⟩, ⟨15,63,27380⟩, ⟨16,63,336455⟩, ⟨17,63,38835⟩, ⟨18,63,20661⟩, ⟨19,63,369416⟩, ⟨20,63,73462⟩, ⟨21,63,139684⟩, ⟨22,63,853⟩]

def row6 : List Edge := [⟨4,63,1⟩, ⟨6,63,91271⟩, ⟨7,63,279858⟩, ⟨8,63,14040⟩, ⟨9,63,49751⟩, ⟨10,63,80006⟩, ⟨11,63,117406⟩, ⟨12,63,16009⟩, ⟨13,63,10329⟩, ⟨14,16431,1⟩, ⟨15,63,92490⟩, ⟨16,63,126288⟩, ⟨17,16431,3908⟩, ⟨18,63,50754⟩, ⟨19,63,227416⟩, ⟨20,63,257331⟩, ⟨21,63,165497⟩, ⟨22,63,253287⟩]

def row7 : List Edge := [⟨6,127,1⟩, ⟨7,127,595133⟩, ⟨8,127,147899⟩, ⟨9,127,35240⟩, ⟨10,127,12899⟩, ⟨11,127,65797⟩, ⟨12,127,324570⟩, ⟨13,127,710711⟩, ⟨14,16447,1⟩, ⟨15,127,83854⟩, ⟨16,127,213820⟩, ⟨17,16447,38835⟩, ⟨18,127,44902⟩, ⟨19,127,15212⟩, ⟨20,127,944188⟩, ⟨21,127,238658⟩, ⟨22,127,853⟩]

def row8 : List Edge := [⟨5,127,595133⟩, ⟨6,127,22833⟩, ⟨8,127,84676⟩, ⟨9,127,147884⟩, ⟨10,1183,1⟩, ⟨11,127,67842⟩, ⟨12,1183,1459⟩, ⟨13,127,78800⟩, ⟨14,127,23894⟩, ⟨15,127,173021⟩, ⟨16,127,227417⟩, ⟨17,127,86045⟩, ⟨18,127,223523⟩, ⟨19,127,320327⟩, ⟨20,127,194451⟩, ⟨21,127,64235⟩, ⟨22,127,91467⟩]

def row9 : List Edge := [⟨4,16447,1⟩, ⟨6,16447,850⟩, ⟨7,16447,21557⟩, ⟨8,16447,62311⟩, ⟨9,16447,58519⟩, ⟨10,16447,1892⟩, ⟨11,16447,31581⟩, ⟨12,16447,15617⟩, ⟨13,16447,17368⟩, ⟨15,16447,25604⟩, ⟨16,16447,49970⟩, ⟨17,147503,1⟩, ⟨18,16447,60983⟩, ⟨19,16447,3418⟩, ⟨20,16447,6842⟩, ⟨21,16447,3676⟩, ⟨22,16447,13690⟩]

def row10 : List Edge := [⟨7,255,1⟩, ⟨8,255,176358⟩, ⟨9,255,18856⟩, ⟨10,1151,1⟩, ⟨11,1151,117406⟩, ⟨12,255,91271⟩, ⟨13,255,492646⟩, ⟨14,1151,1671969⟩, ⟨15,1151,301614⟩, ⟨16,65663,1⟩, ⟨17,1151,402649⟩, ⟨18,1151,158146⟩, ⟨19,255,377465⟩, ⟨20,255,648007⟩, ⟨21,65663,37106⟩, ⟨22,255,853⟩]

def row11 : List Edge := [⟨6,1151,1671969⟩, ⟨7,1151,471619⟩, ⟨8,1151,211235⟩, ⟨9,1151,506323⟩, ⟨10,1151,577072⟩, ⟨11,1151,46824⟩, ⟨12,1151,34874⟩, ⟨13,1151,150245⟩, ⟨15,1151,89291⟩, ⟨16,1151,146050⟩, ⟨17,147519,1⟩, ⟨18,1151,44902⟩, ⟨19,1151,41909⟩, ⟨20,1151,413901⟩, ⟨21,1151,630090⟩, ⟨22,1151,150807⟩]

def row12 : List Edge := [⟨5,65663,91377⟩, ⟨6,65663,9229⟩, ⟨8,65663,58130⟩, ⟨9,65663,38930⟩, ⟨11,65663,67842⟩, ⟨13,65663,11409⟩, ⟨14,65663,12864⟩, ⟨15,65663,146448⟩, ⟨16,65663,102459⟩, ⟨17,65663,67364⟩, ⟨18,65663,90564⟩, ⟨19,65663,165159⟩, ⟨20,65663,151088⟩, ⟨21,65663,5697⟩, ⟨22,65663,7020⟩]

def row13 : List Edge := [⟨4,147519,1⟩, ⟨6,147519,850⟩, ⟨7,147519,6567⟩, ⟨8,147519,7415⟩, ⟨9,147519,3908⟩, ⟨10,147519,1892⟩, ⟨11,147519,7225⟩, ⟨12,147519,15617⟩, ⟨13,147519,665⟩, ⟨15,147519,4613⟩, ⟨16,147519,8887⟩, ⟨18,147519,587⟩, ⟨19,147519,3418⟩, ⟨20,147519,6842⟩, ⟨21,147519,1193⟩, ⟨22,147519,3347⟩]

def row14 : List Edge := [⟨8,511,1⟩, ⟨9,767,1⟩, ⟨10,511,265687⟩, ⟨11,2303,1⟩, ⟨12,511,700256⟩, ⟨13,767,154469⟩, ⟨14,2303,1150985⟩, ⟨15,2303,623904⟩, ⟨16,511,2273394⟩, ⟨17,511,22833⟩, ⟨18,511,1338138⟩, ⟨19,2303,22833⟩, ⟨20,767,60348⟩, ⟨21,511,1296014⟩, ⟨22,511,853⟩]

def row15 : List Edge := [⟨7,511,265687⟩, ⟨8,2303,314593⟩, ⟨9,2303,114809⟩, ⟨11,3199,1⟩, ⟨12,511,91271⟩, ⟨13,2303,12899⟩, ⟨14,2303,941680⟩, ⟨15,2303,83854⟩, ⟨16,511,240762⟩, ⟨17,2303,232163⟩, ⟨18,2303,92610⟩, ⟨19,511,467693⟩, ⟨20,511,586703⟩, ⟨21,511,505115⟩, ⟨22,2303,853⟩]

def row16 : List Edge := [⟨7,511,2273394⟩, ⟨8,511,183521⟩, ⟨9,511,107290⟩, ⟨10,511,240762⟩, ⟨11,511,254933⟩, ⟨12,511,117188⟩, ⟨13,511,38178⟩, ⟨14,511,139382⟩, ⟨15,511,62657⟩, ⟨17,511,963311⟩, ⟨18,511,330190⟩, ⟨19,511,295767⟩, ⟨20,511,416483⟩, ⟨22,511,145556⟩]

def row17 : List Edge := [⟨6,3199,61149⟩, ⟨7,3199,110⟩, ⟨8,3199,85537⟩, ⟨9,3199,35240⟩, ⟨10,3199,27602⟩, ⟨11,3199,4006⟩, ⟨12,3199,9290⟩, ⟨13,3199,9627⟩, ⟨15,3199,56505⟩, ⟨16,3199,126273⟩, ⟨18,3199,6582⟩, ⟨19,3199,41909⟩, ⟨20,3199,43721⟩, ⟨21,3199,4325⟩, ⟨22,3199,41927⟩]

def row18 : List Edge := [⟨9,1023,1⟩, ⟨10,1023,265687⟩, ⟨11,1023,1447274⟩, ⟨12,1023,1705383⟩, ⟨13,1023,1124890⟩, ⟨14,1023,308938⟩, ⟨15,33279,1⟩, ⟨16,1023,183521⟩, ⟨17,1023,14641⟩, ⟨19,1023,401962⟩, ⟨20,1023,527831⟩, ⟨21,1023,1917488⟩, ⟨22,1023,853⟩]

def row19 : List Edge := [⟨8,1023,1⟩, ⟨10,1023,1508802⟩, ⟨11,1023,3626568⟩, ⟨12,1023,693080⟩, ⟨13,8959,1⟩, ⟨14,1023,172826⟩, ⟨15,1023,82348⟩, ⟨16,1023,114809⟩, ⟨17,1023,22833⟩, ⟨18,1023,4218189⟩, ⟨19,1023,168082⟩, ⟨20,8959,3721⟩, ⟨21,1023,669518⟩, ⟨22,1023,347082⟩]

def row20 : List Edge := [⟨8,1023,1447274⟩, ⟨9,1023,3626568⟩, ⟨10,33279,265687⟩, ⟨12,33279,201917⟩, ⟨13,1023,365448⟩, ⟨14,18687,1⟩, ⟨15,18687,109292⟩, ⟨16,1023,369105⟩, ⟨17,1023,666010⟩, ⟨18,1023,393623⟩, ⟨19,18687,82397⟩, ⟨20,1023,587696⟩, ⟨21,1023,1173406⟩, ⟨22,1023,2306978⟩]

def row21 : List Edge := [⟨7,33279,265687⟩, ⟨8,33279,110822⟩, ⟨9,33279,18856⟩, ⟨12,33279,22146⟩, ⟨13,33279,36711⟩, ⟨14,33279,12864⟩, ⟨15,33279,63763⟩, ⟨16,33279,240762⟩, ⟨17,33279,252129⟩, ⟨18,33279,44902⟩, ⟨19,33279,187406⟩, ⟨20,33279,586703⟩, ⟨21,33279,45857⟩, ⟨22,33279,350128⟩]

def row22 : List Edge := [⟨10,2047,1⟩, ⟨11,2047,712359⟩, ⟨12,2047,1745882⟩, ⟨13,9215,1⟩, ⟨14,2047,308938⟩, ⟨15,33791,1⟩, ⟨16,33791,114809⟩, ⟨17,2047,14641⟩, ⟨20,9215,236354⟩, ⟨21,33791,1031445⟩, ⟨22,2047,853⟩]

def row23 : List Edge := [⟨9,33791,1⟩, ⟨10,33791,1116849⟩, ⟨11,33791,697109⟩, ⟨12,33791,26730⟩, ⟨13,33791,33748⟩, ⟨14,33791,56418⟩, ⟨16,33791,168996⟩, ⟨17,33791,14641⟩, ⟨19,33791,225942⟩, ⟨20,33791,511675⟩, ⟨21,33791,20938⟩, ⟨22,33791,314593⟩]

def row24 : List Edge := [⟨8,9215,1⟩, ⟨10,9215,12399⟩, ⟨11,9215,18856⟩, ⟨12,9215,156690⟩, ⟨14,9215,20523⟩, ⟨15,9215,69862⟩, ⟨16,9215,114809⟩, ⟨17,9215,22833⟩, ⟨18,9215,77361⟩, ⟨19,9215,10001⟩, ⟨20,1057535,1⟩, ⟨21,9215,89226⟩, ⟨22,9215,151301⟩]

def row25 : List Edge := [⟨8,2047,177866⟩, ⟨9,33791,991527⟩, ⟨10,33791,29361⟩, ⟨12,33791,463293⟩, ⟨13,2047,116176⟩, ⟨15,51455,1⟩, ⟨16,2047,1923203⟩, ⟨17,33791,346979⟩, ⟨18,2047,473915⟩, ⟨19,51455,6185⟩, ⟨20,2047,287575⟩, ⟨21,2047,1677862⟩, ⟨22,33791,13365⟩]

def row26 : List Edge := [⟨11,4095,1⟩, ⟨13,4095,436702⟩, ⟨15,34815,1⟩, ⟨16,4095,1187287⟩, ⟨17,34815,134615⟩, ⟨21,4095,695724⟩, ⟨22,4095,853⟩]

def row27 : List Edge := [⟨10,4095,436702⟩, ⟨12,4095,26275⟩, ⟨14,4095,308938⟩, ⟨15,4095,50829⟩, ⟨16,4095,507173⟩, ⟨20,1057791,1⟩, ⟨21,4095,1847989⟩]

def row28 : List Edge := [⟨10,34815,1⟩, ⟨11,4095,290889⟩, ⟨12,4095,693080⟩, ⟨13,4095,50829⟩, ⟨14,4095,1752448⟩, ⟨17,34815,14641⟩, ⟨20,4095,552023⟩, ⟨22,4095,6178574⟩]

def row29 : List Edge := [⟨8,1057791,1⟩, ⟨10,1057791,4966⟩, ⟨11,1057791,16807⟩, ⟨12,1057791,19800⟩, ⟨14,1057791,20523⟩, ⟨15,1057791,3721⟩, ⟨16,1057791,85593⟩, ⟨17,1057791,22833⟩, ⟨18,1057791,32797⟩, ⟨19,1057791,7982⟩, ⟨21,1057791,14361⟩, ⟨22,1057791,60962⟩]

def row30 : List Edge := [⟨8,34815,217644⟩, ⟨9,34815,62118⟩, ⟨10,34815,24662⟩, ⟨12,34815,305031⟩, ⟨13,34815,116176⟩, ⟨16,34815,31896⟩, ⟨17,34815,5481⟩, ⟨18,34815,116744⟩, ⟨20,34815,190774⟩, ⟨21,34815,89713⟩, ⟨22,34815,84498⟩]

def markedCount (m : Nat) := ((List.range 23).filter (fun j => m.testBit j)).length
def terminalMasks : List Nat := [4095,34815,1057791]
def graph : List (Nat × List Edge) := [(0,row0),(1,row1),(3,row2),(7,row3),(15,row4),(31,row5),(47,row6),(63,row7),(159,row8),(16431,row9),(127,row10),(16447,row11),(1183,row12),(147503,row13),(255,row14),(1151,row15),(65663,row16),(147519,row17),(511,row18),(767,row19),(2303,row20),(3199,row21),(1023,row22),(33279,row23),(8959,row24),(18687,row25),(2047,row26),(9215,row27),(33791,row28),(1057535,row29),(51455,row30)]
def allMasks := graph.map Prod.fst ++ terminalMasks
theorem closedGraph : allMasks.Nodup ∧ allMasks.contains 0 = true ∧
    graph.all (fun (m,es) => !es.isEmpty && markedCount m < 12 && es.all (fun e =>
      allMasks.contains e.dest && markedCount e.dest == markedCount m + 1)) = true ∧
    terminalMasks.all (fun m => markedCount m == 12 && (nextColumns m).isEmpty) = true := by set_option maxRecDepth 100000 in decide +kernel
def prob0 : Nat → ℚ
  | 0 => (957 / 1292 : ℚ)
  | 1 => (957 / 1292 : ℚ)
  | 3 => (957 / 1292 : ℚ)
  | 7 => (957 / 1292 : ℚ)
  | 15 => (957 / 1292 : ℚ)
  | 31 => (64179 / 86632 : ℚ)
  | 47 => (32059 / 43316 : ℚ)
  | 63 => (705 / 952 : ℚ)
  | 127 => (3777 / 5096 : ℚ)
  | 159 => (64299 / 86632 : ℚ)
  | 255 => (4737 / 6370 : ℚ)
  | 511 => (3 / 4 : ℚ)
  | 767 => (963 / 1274 : ℚ)
  | 1023 => (3 / 4 : ℚ)
  | 1151 => (9363 / 12740 : ℚ)
  | 1183 => (3 / 4 : ℚ)
  | 2047 => (5 / 7 : ℚ)
  | 2303 => (1839 / 2548 : ℚ)
  | 3199 => (3 / 4 : ℚ)
  | 4095 => (1 / 1 : ℚ)
  | 8959 => (72 / 91 : ℚ)
  | 9215 => (6 / 7 : ℚ)
  | 16431 => (31911 / 43316 : ℚ)
  | 16447 => (1875 / 2548 : ℚ)
  | 18687 => (225 / 364 : ℚ)
  | 33279 => (3 / 4 : ℚ)
  | 33791 => (3 / 4 : ℚ)
  | 34815 => (0 / 1 : ℚ)
  | 51455 => (0 / 1 : ℚ)
  | 65663 => (3 / 4 : ℚ)
  | 147503 => (3 / 4 : ℚ)
  | 147519 => (3 / 4 : ℚ)
  | 1057535 => (0 / 1 : ℚ)
  | 1057791 => (0 / 1 : ℚ)
  | _ => 0

def prob1 : Nat → ℚ
  | 0 => (2137 / 9044 : ℚ)
  | 1 => (2137 / 9044 : ℚ)
  | 3 => (2137 / 9044 : ℚ)
  | 7 => (2137 / 9044 : ℚ)
  | 15 => (2137 / 9044 : ℚ)
  | 31 => (224935 / 952952 : ℚ)
  | 47 => (113219 / 476476 : ℚ)
  | 63 => (32189 / 136136 : ℚ)
  | 127 => (13177 / 56056 : ℚ)
  | 159 => (222995 / 952952 : ℚ)
  | 255 => (3205 / 14014 : ℚ)
  | 511 => (905 / 4004 : ℚ)
  | 767 => (207 / 1078 : ℚ)
  | 1023 => (69 / 308 : ℚ)
  | 1151 => (6911 / 28028 : ℚ)
  | 1183 => (905 / 4004 : ℚ)
  | 2047 => (2 / 7 : ℚ)
  | 2303 => (7331 / 28028 : ℚ)
  | 3199 => (1 / 4 : ℚ)
  | 4095 => (0 / 1 : ℚ)
  | 8959 => (0 / 1 : ℚ)
  | 9215 => (0 / 1 : ℚ)
  | 16431 => (117679 / 476476 : ℚ)
  | 16447 => (6917 / 28028 : ℚ)
  | 18687 => (139 / 364 : ℚ)
  | 33279 => (1 / 4 : ℚ)
  | 33791 => (1 / 4 : ℚ)
  | 34815 => (1 / 1 : ℚ)
  | 51455 => (1 / 1 : ℚ)
  | 65663 => (905 / 4004 : ℚ)
  | 147503 => (1 / 4 : ℚ)
  | 147519 => (1 / 4 : ℚ)
  | 1057535 => (0 / 1 : ℚ)
  | 1057791 => (0 / 1 : ℚ)
  | _ => 0

def prob2 : Nat → ℚ
  | 0 => (52 / 2261 : ℚ)
  | 1 => (52 / 2261 : ℚ)
  | 3 => (52 / 2261 : ℚ)
  | 7 => (52 / 2261 : ℚ)
  | 15 => (52 / 2261 : ℚ)
  | 31 => (212 / 9163 : ℚ)
  | 47 => (12 / 539 : ℚ)
  | 63 => (783 / 34034 : ℚ)
  | 127 => (333 / 14014 : ℚ)
  | 159 => (5667 / 238238 : ℚ)
  | 255 => (969 / 35035 : ℚ)
  | 511 => (24 / 1001 : ℚ)
  | 767 => (365 / 7007 : ℚ)
  | 1023 => (2 / 77 : ℚ)
  | 1151 => (648 / 35035 : ℚ)
  | 1183 => (24 / 1001 : ℚ)
  | 2047 => (0 / 1 : ℚ)
  | 2303 => (9 / 539 : ℚ)
  | 3199 => (0 / 1 : ℚ)
  | 4095 => (0 / 1 : ℚ)
  | 8959 => (19 / 91 : ℚ)
  | 9215 => (1 / 7 : ℚ)
  | 16431 => (1944 / 119119 : ℚ)
  | 16447 => (243 / 14014 : ℚ)
  | 18687 => (0 / 1 : ℚ)
  | 33279 => (0 / 1 : ℚ)
  | 33791 => (0 / 1 : ℚ)
  | 34815 => (0 / 1 : ℚ)
  | 51455 => (0 / 1 : ℚ)
  | 65663 => (24 / 1001 : ℚ)
  | 147503 => (0 / 1 : ℚ)
  | 147519 => (0 / 1 : ℚ)
  | 1057535 => (1 / 1 : ℚ)
  | 1057791 => (1 / 1 : ℚ)
  | _ => 0

theorem boundary0 : prob0 4095 = 1 ∧ prob0 34815 = 0 ∧ prob0 1057791 = 0 ∧ prob0 0 = (957 / 1292 : ℚ) := by set_option maxRecDepth 100000 in decide +kernel
theorem boundary1 : prob1 4095 = 0 ∧ prob1 34815 = 1 ∧ prob1 1057791 = 0 ∧ prob1 0 = (2137 / 9044 : ℚ) := by set_option maxRecDepth 100000 in decide +kernel
theorem boundary2 : prob2 4095 = 0 ∧ prob2 34815 = 0 ∧ prob2 1057791 = 1 ∧ prob2 0 = (52 / 2261 : ℚ) := by set_option maxRecDepth 100000 in decide +kernel
end GolayFinite

namespace GolayFinite
/-- A function satisfies the uniform-next-pivot equations on the represented states. -/
def obeys (f : Nat → ℚ) : Prop := ∀ m es, (m,es) ∈ graph →
  f m * (es.length : ℚ) = (es.map fun e => f e.dest).sum

/-- Terminal values and the next-pivot equations determine every recorded state value. -/
theorem uniqueness {f g : Nat → ℚ} (hf : obeys f) (hg : obeys g)
    (leaves : ∀ m ∈ terminalMasks, f m = g m) : ∀ m ∈ allMasks, f m = g m := by
  have hdata := closedGraph.2.2.1
  have every := List.all_eq_true.mp hdata
  have step : ∀ r m, m ∈ allMasks → 12 - markedCount m = r → f m = g m := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro m hm hr
      by_cases last : m ∈ terminalMasks
      · exact leaves m last
      have hn : m ∈ graph.map Prod.fst := by
        simpa [allMasks, last] using hm
      obtain ⟨⟨z, es⟩, hrow, rfl⟩ := List.mem_map.mp hn
      have rowInfo := every (z,es) hrow
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at rowInfo
      have hne : es ≠ [] := by
        intro he
        subst es
        simp at rowInfo
      have hlen : (es.length : ℚ) ≠ 0 := by exact_mod_cast List.length_pos_iff.mpr hne |>.ne'
      apply mul_right_cancel₀ hlen
      rw [hf z es hrow, hg z es hrow]
      apply congrArg List.sum
      apply List.map_congr_left
      intro e he
      have hnext := List.all_eq_true.mp rowInfo.2 e he
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hnext
      have hbound : markedCount z < 12 := rowInfo.1.2
      have rankEq : markedCount e.dest = markedCount z + 1 := hnext.2
      change 12 - markedCount z = r at hr
      exact ih (12 - markedCount e.dest) (by omega) e.dest hnext.1 rfl
  exact fun m hm => step _ m hm rfl

/-- Exact averages on every internal state; the boundary lemmas fix the three absorptions. -/
theorem candidateEquations : obeys prob0 ∧ obeys prob1 ∧ obeys prob2 := by
  have h0 : graph.all (fun (m,es) => decide (prob0 m * (es.length : ℚ) =
    (es.map fun e => prob0 e.dest).sum)) = true := by set_option maxRecDepth 100000 in decide +kernel
  have h1 : graph.all (fun (m,es) => decide (prob1 m * (es.length : ℚ) =
    (es.map fun e => prob1 e.dest).sum)) = true := by set_option maxRecDepth 100000 in decide +kernel
  have h2 : graph.all (fun (m,es) => decide (prob2 m * (es.length : ℚ) =
    (es.map fun e => prob2 e.dest).sum)) = true := by set_option maxRecDepth 100000 in decide +kernel
  exact ⟨fun m es hm => of_decide_eq_true (List.all_eq_true.mp h0 (m,es) hm),
         fun m es hm => of_decide_eq_true (List.all_eq_true.mp h1 (m,es) hm),
         fun m es hm => of_decide_eq_true (List.all_eq_true.mp h2 (m,es) hm)⟩

end GolayFinite

namespace GolayEligibility
open OMA.S_mo_151567
open GolaySampling GolayFinite
open scoped BigOperators

/-- Coordinates encoded by the low n bits. -/
def bitSet (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j => m.testBit j.val

/-- A dual witness distinguishes a column from the span of the marked columns. -/
def dual (q : ℕ) : (Fin 12 → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun v := ∑ i ∈ bitSet 12 q, v i
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' a v := by simp [Pi.smul_apply, Finset.mul_sum, smul_eq_mul]

/-- The primal certificate expresses the column as a sum of marked columns. -/
def primalOK (m s : ℕ) (j : Fin 23) : Bool :=
  decide (bitSet 23 s ⊆ bitSet 23 m) &&
    (List.finRange 12).all (fun i =>
      decide ((∑ a ∈ bitSet 23 s, golay i a) = golay i j))

def dualOK (m q : ℕ) (j : Fin 23) : Bool :=
  (List.finRange 23).all (fun a => decide (a ∈ bitSet 23 m → dual q (col golay a) = 0)) &&
    decide (dual q (col golay j) ≠ 0)

private theorem primal_sound {m s : ℕ} {j : Fin 23} (h : primalOK m s j = true) :
    col golay j ∈ colSpan golay (↑(bitSet 23 m) : Set (Fin 23)) := by
  simp only [primalOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have he : (∑ a ∈ bitSet 23 s, col golay a) = col golay j := by
    ext i
    simpa [col] using h.2 i (List.mem_finRange i)
  rw [← he]
  exact Submodule.sum_mem _ fun a ha => Submodule.subset_span ⟨a, h.1 ha, rfl⟩

private theorem dual_sound {m q : ℕ} {j : Fin 23} (h : dualOK m q j = true) :
    col golay j ∉ colSpan golay (↑(bitSet 23 m) : Set (Fin 23)) := by
  simp only [dualOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have sub : colSpan golay (↑(bitSet 23 m) : Set (Fin 23)) ≤ (dual q).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    exact h.1 a (List.mem_finRange a) ha
  exact fun hj => h.2 (sub hj)

def rowOK (m : ℕ) (cert : List ℕ) : Bool :=
  let next := nextColumns m
  (List.finRange 23).all fun j =>
    let s := cert[j.val]?.getD 0
    if next.contains j.val then dualOK m s j else primalOK m s j

theorem row_sound {m : ℕ} {cert : List ℕ} (h : rowOK m cert = true) (j : Fin 23) :
    j ∈ eligible golay (bitSet 23 m) ↔ j.val ∈ nextColumns m := by
  have hc := List.all_eq_true.mp h j (List.mem_finRange j)
  by_cases hj : j.val ∈ nextColumns m
  · simp [hj, eligible, dual_sound (by simpa [hj] using hc : dualOK m _ j = true)]
  · simp [hj, eligible, primal_sound (by simpa [hj] using hc : primalOK m _ j = true)]

end GolayEligibility

namespace GolayEligibility
open GolayFinite GolaySampling OMA.S_mo_151567

def witnesses0 : List ℕ := [1, 2, 1, 2, 1, 1, 1, 2, 4, 8, 1, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048]
theorem row0Checked : rowOK 0 witnesses0 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses1 : List ℕ := [1, 2, 4, 2, 4, 2, 2, 2, 4, 8, 16, 2, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048]
theorem row1Checked : rowOK 1 witnesses1 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses3 : List ℕ := [1, 2, 4, 8, 4, 8, 4, 4, 4, 8, 16, 32, 4, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048]
theorem row3Checked : rowOK 3 witnesses3 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses7 : List ℕ := [1, 2, 4, 8, 16, 8, 16, 8, 8, 8, 16, 32, 64, 8, 8, 16, 32, 64, 128, 256, 512, 1024, 2048]
theorem row7Checked : rowOK 7 witnesses7 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses15 : List ℕ := [1, 2, 4, 8, 16, 32, 16, 32, 16, 16, 16, 32, 64, 128, 16, 16, 32, 64, 128, 256, 512, 1024, 2048]
theorem row15Checked : rowOK 15 witnesses15 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses31 : List ℕ := [1, 2, 4, 8, 16, 32, 64, 32, 64, 32, 32, 32, 64, 128, 256, 32, 32, 64, 128, 256, 512, 1024, 2048]
theorem row31Checked : rowOK 31 witnesses31 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses47 : List ℕ := [1, 2, 4, 8, 16, 32, 16, 128, 16, 16, 16, 64, 64, 128, 16, 16, 64, 64, 128, 256, 512, 1024, 2048]
theorem row47Checked : rowOK 47 witnesses47 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses63 : List ℕ := [1, 2, 4, 8, 16, 32, 64, 128, 64, 128, 64, 64, 64, 128, 256, 512, 64, 64, 128, 256, 512, 1024, 2048]
theorem row63Checked : rowOK 63 witnesses63 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses159 : List ℕ := [1, 2, 4, 8, 16, 160, 64, 128, 64, 512, 64, 64, 64, 160, 256, 160, 64, 64, 160, 256, 512, 1024, 2048]
theorem row159Checked : rowOK 159 witnesses159 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses16431 : List ℕ := [1, 2, 4, 8, 272, 32, 64, 128, 64, 128, 64, 64, 64, 128, 16384, 272, 64, 64, 128, 272, 528, 1040, 2048]
theorem row16431Checked : rowOK 16431 witnesses16431 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses127 : List ℕ := [1, 2, 4, 8, 16, 32, 64, 128, 256, 128, 256, 128, 128, 128, 256, 512, 1024, 128, 128, 256, 512, 1024, 2048]
theorem row127Checked : rowOK 127 witnesses127 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses16447 : List ℕ := [1, 2, 4, 8, 16, 32, 64, 128, 64, 128, 64, 64, 64, 128, 16384, 768, 64, 64, 128, 1280, 768, 1280, 2048]
theorem row16447Checked : rowOK 16447 witnesses16447 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses1183 : List ℕ := [1, 2, 4, 8, 16, 224, 224, 128, 224, 512, 1024, 224, 1183, 224, 320, 224, 320, 320, 224, 320, 512, 1088, 2048]
theorem row1183Checked : rowOK 1183 witnesses1183 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses147503 : List ℕ := [1, 2, 4, 8, 272, 32, 192, 192, 192, 192, 192, 528, 272, 192, 16384, 272, 192, 131072, 192, 272, 528, 1040, 2112]
theorem row147503Checked : rowOK 147503 witnesses147503 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses255 : List ℕ := [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 256, 512, 256, 256, 256, 512, 1024, 2048, 256, 256, 512, 1024, 2048]
theorem row255Checked : rowOK 255 witnesses255 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses1151 : List ℕ := [1, 2, 4, 8, 16, 32, 64, 128, 1280, 128, 1024, 128, 128, 128, 512, 512, 1280, 128, 128, 512, 512, 1280, 2048]
theorem row1151Checked : rowOK 1151 witnesses1151 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses65663 : List ℕ := [1, 2, 4, 8, 16, 32, 64, 128, 256, 128, 256, 128, 128, 128, 256, 512, 65536, 128, 128, 256, 512, 65659, 3072]
theorem row65663Checked : rowOK 65663 witnesses65663 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses147519 : List ℕ := [1, 2, 4, 8, 16, 32, 192, 192, 192, 192, 192, 768, 768, 192, 16384, 768, 192, 131072, 192, 1280, 768, 1280, 2112]
theorem row147519Checked : rowOK 147519 witnesses147519 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses511 : List ℕ := [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 512, 1024, 512, 512, 512, 1024, 2048, 493, 512, 512, 1024, 2048]
theorem row511Checked : rowOK 511 witnesses511 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses767 : List ℕ := [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 256, 2048, 256, 256, 256, 1024, 1024, 2048, 256, 256, 1024, 1024, 2048]
theorem row767Checked : rowOK 767 witnesses767 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses2303 : List ℕ := [1, 2, 4, 8, 16, 32, 64, 128, 256, 2560, 256, 2048, 256, 256, 256, 1024, 1024, 2560, 256, 256, 1024, 1024, 2560]
theorem row2303Checked : rowOK 2303 witnesses2303 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses3199 : List ℕ := [1, 2, 4, 8, 16, 32, 64, 640, 1280, 2176, 1024, 2048, 640, 1280, 640, 640, 1280, 640, 640, 640, 640, 1280, 2176]
theorem row3199Checked : rowOK 3199 witnesses3199 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses1023 : List ℕ := [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 1024, 2048, 1024, 1024, 1024, 2048, 493, 986, 1024, 1024, 2048]
theorem row1023Checked : rowOK 1023 witnesses1023 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses33279 : List ℕ := [1, 2, 4, 8, 16, 32, 64, 128, 256, 1536, 1536, 1536, 1536, 1536, 2560, 32768, 1536, 2560, 493, 1536, 2560, 1536, 2560]
theorem row33279Checked : rowOK 33279 witnesses33279 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses8959 : List ℕ := [1, 2, 4, 8, 16, 32, 64, 128, 2304, 512, 1024, 2304, 1024, 8192, 1024, 1024, 1024, 2304, 2304, 2304, 1024, 1024, 2304]
theorem row8959Checked : rowOK 8959 witnesses8959 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses18687 : List ℕ := [1, 2, 4, 8, 16, 32, 64, 128, 1280, 2816, 2816, 2048, 2816, 1280, 16384, 1280, 1280, 2816, 1280, 1280, 1280, 1280, 2816]
theorem row18687Checked : rowOK 18687 witnesses18687 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses2047 : List ℕ := [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 1183, 2048, 1763, 2048, 2048, 2048, 493, 986, 1972, 2048, 2048]
theorem row2047Checked : rowOK 2047 witnesses2047 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses9215 : List ℕ := [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 8510, 1024, 8192, 1024, 1024, 1024, 9095, 493, 986, 1024, 1024, 9073]
theorem row9215Checked : rowOK 9215 witnesses9215 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses33791 : List ℕ := [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 3072, 3072, 3072, 3072, 3072, 32768, 33493, 3072, 493, 986, 3072, 33454, 3072]
theorem row33791Checked : rowOK 33791 witnesses33791 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses1057535 : List ℕ := [1, 2, 4, 8, 16, 32, 64, 128, 2304, 512, 2304, 2304, 2304, 8192, 2304, 2304, 2304, 2304, 2304, 2304, 1048576, 2304, 2304]
theorem row1057535Checked : rowOK 1057535 witnesses1057535 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses51455 : List ℕ := [1, 2, 4, 8, 16, 32, 64, 128, 2816, 2816, 2816, 2048, 2816, 2816, 16384, 32768, 2816, 2816, 2816, 51455, 2816, 2816, 2816]
theorem row51455Checked : rowOK 51455 witnesses51455 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses4095 : List ℕ := [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 1183, 2366, 1763, 3526, 3859, 2745, 493, 986, 1972, 3944, 2639]
theorem row4095Checked : rowOK 4095 witnesses4095 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses34815 : List ℕ := [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 34246, 1183, 34040, 1763, 32768, 33493, 34687, 493, 986, 1972, 33454, 34697]
theorem row34815Checked : rowOK 34815 witnesses34815 = true := by set_option maxRecDepth 100000 in decide +kernel

def witnesses1057791 : List ℕ := [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1049524, 8510, 1049387, 8192, 1048919, 1057612, 1057177, 9095, 493, 986, 1048576, 1057250, 9073]
theorem row1057791Checked : rowOK 1057791 witnesses1057791 = true := by set_option maxRecDepth 100000 in decide +kernel

/-- Every edge list agrees with the original generator's column-span test. -/
theorem original_eligible {m : ℕ} (hm : m ∈ allMasks) (j : Fin 23) :
    j ∈ eligible golay (bitSet 23 m) ↔ j.val ∈ nextColumns m := by
  have cases : m = 0 ∨ m = 1 ∨ m = 3 ∨ m = 7 ∨ m = 15 ∨ m = 31 ∨ m = 47 ∨ m = 63 ∨ m = 159 ∨ m = 16431 ∨ m = 127 ∨ m = 16447 ∨ m = 1183 ∨ m = 147503 ∨ m = 255 ∨ m = 1151 ∨ m = 65663 ∨ m = 147519 ∨ m = 511 ∨ m = 767 ∨ m = 2303 ∨ m = 3199 ∨ m = 1023 ∨ m = 33279 ∨ m = 8959 ∨ m = 18687 ∨ m = 2047 ∨ m = 9215 ∨ m = 33791 ∨ m = 1057535 ∨ m = 51455 ∨ m = 4095 ∨ m = 34815 ∨ m = 1057791 := by
    simpa only [allMasks, graph, terminalMasks, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] using hm
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_sound row0Checked j
  · exact row_sound row1Checked j
  · exact row_sound row3Checked j
  · exact row_sound row7Checked j
  · exact row_sound row15Checked j
  · exact row_sound row31Checked j
  · exact row_sound row47Checked j
  · exact row_sound row63Checked j
  · exact row_sound row159Checked j
  · exact row_sound row16431Checked j
  · exact row_sound row127Checked j
  · exact row_sound row16447Checked j
  · exact row_sound row1183Checked j
  · exact row_sound row147503Checked j
  · exact row_sound row255Checked j
  · exact row_sound row1151Checked j
  · exact row_sound row65663Checked j
  · exact row_sound row147519Checked j
  · exact row_sound row511Checked j
  · exact row_sound row767Checked j
  · exact row_sound row2303Checked j
  · exact row_sound row3199Checked j
  · exact row_sound row1023Checked j
  · exact row_sound row33279Checked j
  · exact row_sound row8959Checked j
  · exact row_sound row18687Checked j
  · exact row_sound row2047Checked j
  · exact row_sound row9215Checked j
  · exact row_sound row33791Checked j
  · exact row_sound row1057535Checked j
  · exact row_sound row51455Checked j
  · exact row_sound row4095Checked j
  · exact row_sound row34815Checked j
  · exact row_sound row1057791Checked j

end GolayEligibility

namespace GolayTransport
open OMA.S_mo_151567 GolaySampling GolayEligibility
open scoped BigOperators
noncomputable section

abbrev RowSpace {k n} (M : Gen k n) := Submodule.span (ZMod 2) (Set.range M)

/-- Pull back a row vector along a permutation of coordinates. -/
def pull {n} (σ : Equiv.Perm (Fin n)) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun v := v ∘ σ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear witnesses for the relabeling on rows and columns. -/
structure Forward {k n} (M : Gen k n) (σ : Equiv.Perm (Fin n)) : Prop where
  columns : ∃ A : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2),
    ∀ j, A (col M j) = col M (σ j)
  rows : ∀ i, M i ∘ σ ∈ RowSpace M

theorem Forward.row_mem {k n} {M : Gen k n} {σ : Equiv.Perm (Fin n)}
    (h : Forward M σ) {w} (hw : w ∈ RowSpace M) : w ∘ σ ∈ RowSpace M := by
  have incl : RowSpace M ≤ (RowSpace M).comap (pull σ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h.rows i
  exact incl hw

theorem Forward.col_mem {k n} {M : Gen k n} {σ : Equiv.Perm (Fin n)} (h : Forward M σ)
    (B : Finset (Fin n)) (j : Fin n) (hj : col M j ∈ colSpan M (B : Set (Fin n))) :
    col M (σ j) ∈ colSpan M (↑(B.map σ.toEmbedding) : Set (Fin n)) := by
  obtain ⟨A,hA⟩ := h.columns
  have incl : colSpan M (B : Set (Fin n)) ≤
      (colSpan M (↑(B.map σ.toEmbedding) : Set (Fin n))).comap A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,hb,rfl⟩
    change A (col M b) ∈ colSpan M (↑(B.map σ.toEmbedding) : Set (Fin n))
    rw [hA]
    exact Submodule.subset_span ⟨σ b, Finset.mem_map.mpr ⟨b,hb,rfl⟩, rfl⟩
  rw [← hA]
  exact incl hj

def marked {k n} (M : Gen k n) (B : Finset (Fin n)) (w : Fin n → ZMod 2) : Prop :=
  w ∈ RowSpace M ∧ (B.filter fun j => w j = 1).card = 1

def stable {k n} (M : Gen k n) (B : Finset (Fin n)) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ w, marked M B w ↔ marked M B (w ∘ π)

theorem marked_map {k n} {M : Gen k n} {σ : Equiv.Perm (Fin n)}
    (h : Forward M σ) (hi : Forward M σ.symm) (B : Finset (Fin n)) (w) :
    marked M (B.map σ.toEmbedding) w ↔ marked M B (w ∘ σ) := by
  have code : w ∈ RowSpace M ↔ w ∘ σ ∈ RowSpace M := by
    refine ⟨h.row_mem, fun hw => ?_⟩
    simpa [Function.comp_assoc] using hi.row_mem hw
  simp only [marked, code, Finset.filter_map, Finset.card_map]
  rfl

theorem stable_map {k n} {M : Gen k n} {σ : Equiv.Perm (Fin n)}
    (h : Forward M σ) (hi : Forward M σ.symm) (B : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    stable M B π ↔ stable M (B.map σ.toEmbedding) (σ.permCongr π) := by
  have comp (w : Fin n → ZMod 2) : (w ∘ σ.permCongr π) ∘ σ = (w ∘ σ) ∘ π := by
    ext j
    simp [Function.comp]
  constructor
  · intro hp w
    rw [marked_map h hi, marked_map h hi, comp]
    exact hp _
  · intro hp w
    specialize hp (w ∘ σ.symm)
    rw [marked_map h hi, marked_map h hi, comp] at hp
    simpa [Function.comp_assoc] using hp

theorem symmetry_of_forward {k n} {M : Gen k n} {σ : Equiv.Perm (Fin n)}
    (h : Forward M σ) (hi : Forward M σ.symm) : Symmetry M σ := by
  classical
  constructor
  · intro B
    ext j
    obtain ⟨a,rfl⟩ := σ.surjective j
    have dep : col M a ∈ colSpan M (B : Set (Fin n)) ↔
      col M (σ a) ∈ colSpan M (↑(B.map σ.toEmbedding) : Set (Fin n)) := by
      refine ⟨h.col_mem _ _, fun ha => ?_⟩
      simpa [Finset.map_map] using hi.col_mem _ _ ha
    simp [eligible, dep]
  · intro B
    symm
    apply Finset.card_equiv (σ.permCongr)
    intro π
    simpa only [stable, marked, RowSpace, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and] using stable_map h hi B π

/-- Twelve explicit row sums certify both actions on the concrete Golay generator. -/
theorem forward_of_rows (σ : Equiv.Perm (Fin 23)) (q : Fin 12 → ℕ)
    (h : ∀ i j, dual (q i) (col golay j) = golay i (σ j)) : Forward golay σ := by
  constructor
  · refine ⟨LinearMap.pi (fun i : Fin 12 => dual (q i)), fun j => ?_⟩
    exact funext fun i => h i j
  · intro i
    have eqn : golay i ∘ σ = ∑ a ∈ bitSet 12 (q i), golay a := by
      ext j
      change golay i (σ j) = (∑ a ∈ bitSet 12 (q i), fun b : Fin 23 => golay a b) j
      rw [Finset.sum_apply]
      exact (h i j).symm
    rw [eqn]
    exact Submodule.sum_mem _ fun a _ => Submodule.subset_span ⟨a,rfl⟩

end
end GolayTransport

namespace GolayTransport
open OMA.S_mo_151567 GolaySampling GolayEligibility

/-- The backward cyclic shift used by the orbit witnesses. -/
def rot : Equiv.Perm (Fin 23) where
  toFun := ![22, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
  invFun := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 0]
  left_inv := by set_option maxRecDepth 100000 in decide +kernel
  right_inv := by set_option maxRecDepth 100000 in decide +kernel

def rotCoeffs : Fin 12 → ℕ := ![2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 3877]

def rotInvCoeffs : Fin 12 → ℕ := ![3986, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024]

theorem rot_symmetry : Symmetry golay rot :=
  symmetry_of_forward (forward_of_rows rot rotCoeffs (by set_option maxRecDepth 100000 in decide +kernel))
    (forward_of_rows rot.symm rotInvCoeffs (by set_option maxRecDepth 100000 in decide +kernel))

/-- The inverse cycle product used by the orbit witnesses. -/
def tw : Equiv.Perm (Fin 23) where
  toFun := ![0, 1, 8, 4, 18, 5, 9, 22, 6, 16, 17, 10, 3, 12, 15, 20, 2, 7, 13, 14, 21, 19, 11]
  invFun := ![0, 1, 16, 12, 3, 5, 8, 17, 2, 6, 11, 22, 13, 18, 19, 14, 9, 10, 4, 21, 15, 20, 7]
  left_inv := by set_option maxRecDepth 100000 in decide +kernel
  right_inv := by set_option maxRecDepth 100000 in decide +kernel

def twCoeffs : Fin 12 → ℕ := ![4013, 4074, 188, 372, 508, 4064, 3988, 3856, 1732, 2368, 512, 3200]

def twInvCoeffs : Fin 12 → ℕ := ![133, 3986, 3944, 4016, 832, 3124, 124, 4008, 104, 1024, 1468, 532]

theorem tw_symmetry : Symmetry golay tw :=
  symmetry_of_forward (forward_of_rows tw twCoeffs (by set_option maxRecDepth 100000 in decide +kernel))
    (forward_of_rows tw.symm twInvCoeffs (by set_option maxRecDepth 100000 in decide +kernel))

theorem symm_trans {k n} (M : Gen k n) (a b : Equiv.Perm (Fin n))
    (ha : Symmetry M a) (hb : Symmetry M b) : Symmetry M (a.trans b) := by
  have mt (B : Finset (Fin n)) : B.map (a.trans b).toEmbedding =
      (B.map a.toEmbedding).map b.toEmbedding := by rw [Finset.map_map]; rfl
  constructor
  · intro B; rw [mt, hb.eligible_map, ha.eligible_map, ← mt]
  · intro B; rw [mt, hb.order_map, ha.order_map]

/-- Decode the edge word as a genuine permutation of the 23 labels. -/
def wordPerm : ℕ → ℕ → Equiv.Perm (Fin 23)
  | 0, _ => Equiv.refl _
  | r+1, w => if w ≤ 1 then Equiv.refl _ else
      (if w % 2 = 0 then rot else tw).trans (wordPerm r (w / 2))

theorem word_symmetry (r w : ℕ) : Symmetry golay (wordPerm r w) := by
  have idS : Symmetry golay (Equiv.refl _) := ⟨by simp, by simp⟩
  induction r generalizing w with
  | zero => exact idS
  | succ r ih =>
    simp only [wordPerm]
    split_ifs with small even
    · exact idS
    · exact symm_trans _ _ _ rot_symmetry (ih _)
    · exact symm_trans _ _ _ tw_symmetry (ih _)

end GolayTransport

namespace GolayTransport
open OMA.S_mo_151567 GolaySampling GolayEligibility GolayFinite
open scoped BigOperators

def label (e : Edge) : Fin 23 := ⟨e.col % 23, Nat.mod_lt _ (by decide)⟩

def checkRow (m : ℕ) (es : List Edge) : Bool :=
  let js := es.map label
  decide js.Nodup &&
    (List.finRange 23).all (fun j => decide (j ∈ js ↔ j.val ∈ nextColumns m)) &&
    es.all fun e => e.col < 23 &&
      (List.finRange 23).all fun j =>
        decide ((wordPerm 22 e.word j ∈ bitSet 23 e.dest) ↔ (j = label e ∨ j ∈ bitSet 23 m))

private theorem audit0 : checkRow 0 row0 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit1 : checkRow 1 row1 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit2 : checkRow 3 row2 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit3 : checkRow 7 row3 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit4 : checkRow 15 row4 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit5 : checkRow 31 row5 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit6 : checkRow 47 row6 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit7 : checkRow 63 row7 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit8 : checkRow 159 row8 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit9 : checkRow 16431 row9 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit10 : checkRow 127 row10 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit11 : checkRow 16447 row11 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit12 : checkRow 1183 row12 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit13 : checkRow 147503 row13 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit14 : checkRow 255 row14 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit15 : checkRow 1151 row15 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit16 : checkRow 65663 row16 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit17 : checkRow 147519 row17 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit18 : checkRow 511 row18 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit19 : checkRow 767 row19 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit20 : checkRow 2303 row20 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit21 : checkRow 3199 row21 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit22 : checkRow 1023 row22 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit23 : checkRow 33279 row23 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit24 : checkRow 8959 row24 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit25 : checkRow 18687 row25 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit26 : checkRow 2047 row26 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit27 : checkRow 9215 row27 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit28 : checkRow 33791 row28 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit29 : checkRow 1057535 row29 = true := by set_option maxRecDepth 100000 in decide +kernel
private theorem audit30 : checkRow 51455 row30 = true := by set_option maxRecDepth 100000 in decide +kernel

theorem graph_checked : graph.all (fun (m,es) => checkRow m es) = true := by
  simp [graph, audit0, audit1, audit2, audit3, audit4, audit5, audit6, audit7, audit8, audit9, audit10, audit11, audit12, audit13, audit14, audit15, audit16, audit17, audit18, audit19, audit20, audit21, audit22, audit23, audit24, audit25, audit26, audit27, audit28, audit29, audit30]

/-- The actual continuation law satisfies every reduced averaging equation. -/
theorem original_obeys (t : ℕ) : obeys (fun m => continuation golay t (bitSet 23 m)) := by
  classical
  intro m es hm
  have data := List.all_eq_true.mp graph_checked (m, es) hm
  change checkRow m es = true at data
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at data
  have hm' : m ∈ allMasks := List.mem_append_left _ (List.mem_map.mpr ⟨(m,es),hm,rfl⟩)
  have eqset : eligible golay (bitSet 23 m) = (es.map label).toFinset := by
    ext j
    simpa using (original_eligible hm' j).trans ((data.1.2 j (List.mem_finRange j)).symm)
  have counts := balanced_continuation golay t (bitSet 23 m)
  unfold balancedAt at counts
  rw [eqset, List.toFinset_card_of_nodup data.1.1, List.length_map,
    List.sum_toFinset _ data.1.1, List.map_map] at counts
  rw [mul_comm, ← counts]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  have step := (data.2 e he).2
  have destination : (insert (label e) (bitSet 23 m)).map (wordPerm 22 e.word).toEmbedding =
      bitSet 23 e.dest := by
    ext a
    obtain ⟨j,rfl⟩ := (wordPerm 22 e.word).surjective a
    simpa using (step j (List.mem_finRange j)).symm
  change continuation golay t (insert (label e) (bitSet 23 m)) = continuation golay t (bitSet 23 e.dest)
  rw [← destination]
  exact (continuation_map golay t _ (word_symmetry _ _) _).symm

end GolayTransport

namespace GolayTransport
open OMA.S_mo_151567 GolaySampling GolayEligibility GolayFinite
noncomputable section

private theorem leaf_value (m t : ℕ) (hm : m ∈ terminalMasks) :
    continuation golay t (bitSet 23 m) = if basisOrder golay (bitSet 23 m) = t then 1 else 0 := by
  apply terminal_continuation
  have all := List.all_eq_true.mp closedGraph.2.2.2 m hm
  simp only [Bool.and_eq_true] at all
  have hn : nextColumns m = [] := by simpa using all.2
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  have hm' : m ∈ allMasks := List.mem_append_right _ hm
  simpa [hn] using (original_eligible hm' j).mp hj

/-- It suffices to identify the stabilizer orders of three explicit systematic row sets.
All averaging statements here refer to the original random permutation experiment. -/
theorem suffice_terminal_orders
    (h0 : basisOrder golay (bitSet 23 4095) = 20)
    (h1 : basisOrder golay (bitSet 23 34815) = 60)
    (h2 : basisOrder golay (bitSet 23 1057791) = 660) : type_of% @OMA.S_mo_151567.main := by
  apply GolayProgress.suffice_golay
  intro t
  have empty : bitSet 23 0 = ∅ := by set_option maxRecDepth 100000 in decide +kernel
  rw [frequency_eq_continuation, ← empty]
  let f := fun m => continuation golay t (bitSet 23 m)
  have eq_leaf (m : ℕ) (hm : m ∈ terminalMasks) := leaf_value m t hm
  have hcases (m : ℕ) (hm : m ∈ terminalMasks) : m = 4095 ∨ m = 34815 ∨ m = 1057791 := by
    simpa [terminalMasks] using hm
  have bound (g : ℕ → ℚ) (hg : obeys g) (h : ∀ m ∈ terminalMasks, f m = g m) :
      f 0 = g 0 := uniqueness (original_obeys t) hg h 0 (by set_option maxRecDepth 100000 in decide +kernel)
  change f 0 = _
  by_cases e0 : t = 20
  · subst t
    rw [bound prob0 candidateEquations.1]
    · exact boundary0.2.2.2
    · intro m hm; rw [show f m = _ from eq_leaf m hm]
      rcases hcases m hm with rfl|rfl|rfl <;> simp [h0,h1,h2,prob0]
  by_cases e1 : t = 60
  · subst t
    rw [bound prob1 candidateEquations.2.1]
    · exact boundary1.2.2.2
    · intro m hm; rw [show f m = _ from eq_leaf m hm]
      rcases hcases m hm with rfl|rfl|rfl <;> simp [h0,h1,h2,prob1]
  by_cases e2 : t = 660
  · subst t
    rw [bound prob2 candidateEquations.2.2]
    · exact boundary2.2.2.2
    · intro m hm; rw [show f m = _ from eq_leaf m hm]
      rcases hcases m hm with rfl|rfl|rfl <;> simp [h0,h1,h2,prob2]
  · simp only [e0, e1, e2, if_false]
    apply bound (fun _ => 0) (by intro m es hm; simp)
    intro m hm; rw [show f m = _ from eq_leaf m hm]
    rcases hcases m hm with rfl|rfl|rfl <;> simp [h0,h1,h2, Ne.symm e0, Ne.symm e1, Ne.symm e2]

end
end GolayTransport

namespace GolayTerminal
open OMA.S_mo_151567 GolayTransport GolayEligibility
open scoped BigOperators

def word (r : ℕ) (j : Fin 23) : ZMod 2 := if r.testBit j.val then 1 else 0

noncomputable def reconstruct (B : Finset (Fin 23)) (R : Fin 23 → Fin 23 → ZMod 2) :
    (Fin 23 → ZMod 2) →ₗ[ZMod 2] (Fin 23 → ZMod 2) where
  toFun w := ∑ b ∈ B, w b • R b
  map_add' u v := by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a w := by simp [Pi.smul_apply, Finset.smul_sum, smul_smul]

/-- Explicit rows, coefficient witnesses in the original generator, and interpolation
on each generator row suffice to identify the *entire* set in basisOrder. -/
theorem marked_eq_rows (B : Finset (Fin 23)) (R : Fin 23 → Fin 23 → ZMod 2)
    (q : Fin 23 → ℕ)
    (lift : ∀ a ∈ B, ∀ j, R a j = ∑ i ∈ bitSet 12 (q a), golay i j)
    (identity : ∀ a ∈ B, ∀ b ∈ B, R a b = if a = b then 1 else 0)
    (recover : ∀ i j, (∑ a ∈ B, golay i a * R a j) = golay i j)
    (w : Fin 23 → ZMod 2) : marked golay B w ↔ w ∈ B.image R := by
  classical
  have inCode (a : Fin 23) (ha : a ∈ B) : R a ∈ RowSpace golay := by
    have hl : R a = ∑ i ∈ bitSet 12 (q a), fun b : Fin 23 => golay i b := by
      funext j
      rw [Finset.sum_apply]
      exact lift a ha j
    rw [hl]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i,rfl⟩
  have sub : RowSpace golay ≤ LinearMap.eqLocus (reconstruct B R) LinearMap.id := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_eqLocus.mpr
    ext j
    change (∑ a ∈ B, golay i a • R a) j = golay i j
    rw [Finset.sum_apply]
    exact recover i j
  have equal_on_basis (w v : Fin 23 → ZMod 2) (hw : w ∈ RowSpace golay)
      (hv : v ∈ RowSpace golay) (agree : ∀ b ∈ B, w b = v b) : w = v := by
    have eqw : reconstruct B R w = w := sub hw
    have eqv : reconstruct B R v = v := sub hv
    rw [← eqw, ← eqv]
    exact Finset.sum_congr rfl (fun b hb => by rw [agree b hb])
  constructor
  · rintro ⟨hw, hc⟩
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hc
    have atA : a ∈ B ∧ w a = 1 := Finset.mem_filter.mp (ha ▸ Finset.mem_singleton_self a)
    apply Finset.mem_image.mpr
    refine ⟨a, atA.1, (equal_on_basis _ _ hw (inCode a atA.1) ?_).symm⟩
    intro b hb
    rw [identity a atA.1 b hb]
    by_cases he : a = b
    · subst b; simpa using atA.2
    · simp only [he, if_false]
      have hbit : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by set_option maxRecDepth 100000 in decide +kernel
      apply (hbit _).resolve_right
      intro hone
      have hsingle : b ∈ B.filter (fun j => w j = 1) := Finset.mem_filter.mpr ⟨hb,hone⟩
      rw [ha, Finset.mem_singleton] at hsingle
      exact he hsingle.symm
  · intro hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    refine ⟨inCode a ha, Finset.card_eq_one.mpr ⟨a,?_⟩⟩
    ext b
    simp only [Finset.mem_filter, Finset.mem_singleton]
    by_cases hb : b ∈ B
    · rw [identity a ha b hb]
      by_cases he : a = b <;> simp [he, hb, eq_comm]
    · have bad : b ≠ a := fun he => hb (he ▸ ha)
      simp [hb,bad]

def interpolationOK (B : Finset (Fin 23)) (R : Fin 23 → Fin 23 → ZMod 2) : Bool :=
  (List.finRange 12).all fun i => (List.finRange 23).all fun j =>
    decide ((∑ a ∈ B, golay i a * R a j) = golay i j)

theorem interpolate {B R} (h : interpolationOK B R = true) (i j) :
    (∑ a ∈ B, golay i a * R a j) = golay i j :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j))

def rowTable (v : List ℕ) (a : Fin 23) := v[a.val]?.getD 0

def table0 : List ℕ := [4673537, 4845570, 5550084, 7221256, 1781776, 3563552, 7127104, 2019456, 4038912, 8077824, 3265536, 6531072, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def coeffs0 : List ℕ := [3877, 3658, 3220, 2344, 592, 1184, 2368, 640, 1280, 2560, 1024, 2048, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def rows0 (a : Fin 23) := word (rowTable table0 a)
theorem marked0 (w : Fin 23 → ZMod 2) : marked golay (bitSet 23 4095) w ↔
    w ∈ (bitSet 23 4095).image rows0 :=
  marked_eq_rows (bitSet 23 4095) rows0 (rowTable coeffs0) (by set_option maxRecDepth 100000 in decide +kernel) (by set_option maxRecDepth 100000 in decide +kernel)
    (interpolate (by set_option maxRecDepth 100000 in decide +kernel)) w

def table1 : List ℕ := [4673537, 2775042, 3610628, 7221256, 1781776, 3563552, 1009728, 8222848, 6162688, 8077824, 5405696, 0, 0, 0, 0, 6531072, 0, 0, 0, 0, 0, 0, 0]
def coeffs1 : List ℕ := [3877, 1610, 1172, 2344, 592, 1184, 320, 2688, 3328, 2560, 3072, 0, 0, 0, 0, 2048, 0, 0, 0, 0, 0, 0, 0]
def rows1 (a : Fin 23) := word (rowTable table1 a)
theorem marked1 (w : Fin 23 → ZMod 2) : marked golay (bitSet 23 34815) w ↔
    w ∈ (bitSet 23 34815).image rows1 :=
  marked_eq_rows (bitSet 23 34815) rows1 (rowTable coeffs1) (by set_option maxRecDepth 100000 in decide +kernel) (by set_option maxRecDepth 100000 in decide +kernel)
    (interpolate (by set_option maxRecDepth 100000 in decide +kernel)) w

def table2 : List ℕ := [4673537, 2775042, 445444, 890888, 4803600, 6560800, 7127104, 3081344, 7331072, 4888064, 0, 0, 0, 6531072, 0, 0, 0, 0, 0, 0, 3265536, 0, 0]
def coeffs2 : List ℕ := [3877, 1610, 148, 296, 3664, 2208, 2368, 1664, 2304, 3584, 0, 0, 0, 2048, 0, 0, 0, 0, 0, 0, 1024, 0, 0]
def rows2 (a : Fin 23) := word (rowTable table2 a)
theorem marked2 (w : Fin 23 → ZMod 2) : marked golay (bitSet 23 1057791) w ↔
    w ∈ (bitSet 23 1057791).image rows2 :=
  marked_eq_rows (bitSet 23 1057791) rows2 (rowTable coeffs2) (by set_option maxRecDepth 100000 in decide +kernel) (by set_option maxRecDepth 100000 in decide +kernel)
    (interpolate (by set_option maxRecDepth 100000 in decide +kernel)) w

end GolayTerminal

namespace GolayTerminal
open OMA.S_mo_151567 GolayTransport GolayEligibility
open scoped BigOperators
abbrev X := Fin 23
abbrev Word := X → ZMod 2

/-- The symmetry subgroup of W fixing each listed coordinate. -/
def fixers (W : Finset Word) (A : List X) : Subgroup (Equiv.Perm X) where
  carrier p := (∀ v : Word, v ∈ W ↔ v ∘ p ∈ W) ∧ ∀ a ∈ A, p a = a
  one_mem' := ⟨fun _ => Iff.rfl, fun _ _ => rfl⟩
  mul_mem' {p q} hp hq := ⟨fun w => (hp.1 w).trans (hq.1 (w ∘ p)),
      fun a ha => by change p (q a) = a; rw [hq.2 a ha, hp.2 a ha]⟩
  inv_mem' {p} hp := ⟨fun w => by simpa [Function.comp_assoc] using (hp.1 (w ∘ p.symm)).symm,
      fun a ha => by change p.symm a = a; exact (p.symm_apply_eq.mpr (hp.2 a ha).symm)⟩

theorem basisOrder_eq_card (B : Finset X) (W : Finset Word)
    (hW : ∀ w, marked golay B w ↔ w ∈ W) : basisOrder golay B = Nat.card (fixers W []) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (∀ w : Word, marked golay B w ↔ marked golay B (w ∘ p)) ↔
    (∀ w : Word, w ∈ W ↔ w ∘ p ∈ W) ∧ ∀ a ∈ ([] : List X), p a = a
  simp only [hW, List.not_mem_nil, false_implies, implies_true, and_true]

/-- The number of marked rows incident with both coordinates is a group invariant. -/
def overlap (W : Finset Word) (x y : X) := (W.filter fun v => v x = 1 ∧ v y = 1).card

theorem overlap_inv (W : Finset Word) (A : List X) (p : Equiv.Perm X) (hp : p ∈ fixers W A)
    (x y : X) : overlap W (p x) (p y) = overlap W x y := by
  let reindex : Word ≃ Word := {
    toFun := fun w => w ∘ p
    invFun := fun w => w ∘ p.symm
    left_inv := fun w => by funext j; simp [Function.comp]
    right_inv := fun w => by funext j; simp [Function.comp] }
  apply Finset.card_equiv reindex
  intro w
  simp only [Finset.mem_filter]
  exact and_congr (hp.1 w) Iff.rfl

def invariant (W : Finset Word) (A : List X) (c : X → ℕ) :=
  ∀ p ∈ fixers W A, ∀ x, c (p x) = c x

def anchor : List X → X → ℕ
  | [], _ => 0
  | a :: as, x => if x = a then as.length+1 else anchor as x

theorem anchor_inv {p : Equiv.Perm X} (A : List X) (h : ∀ a ∈ A, p a = a) (x : X) :
    anchor A (p x) = anchor A x := by
  induction A with
  | nil => rfl
  | cons a as ih =>
    have ha : p a = a := h a (by simp)
    have he : p x = a ↔ x = a := calc
      p x = a ↔ p x = p a := by rw [ha]
      _ ↔ _ := p.injective.eq_iff
    simp only [anchor, he, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

def initial (adj : X → X → ℕ) (A : List X) (x : X) := anchor A x * 13 + adj x x

def score (adj : X → X → ℕ) (c : X → ℕ) (x : X) :=
  ∑ y : X, ((c y + 11) ^ (adj x y + 1)) % 8191

theorem initial_inv {W : Finset Word} {adj : X → X → ℕ} (edges : ∀ x y, adj x y = overlap W x y)
    (A : List X) : invariant W A (initial adj A) := by
  intro p hp x
  simp only [initial, edges, anchor_inv A hp.2, overlap_inv W A p hp]

theorem score_inv {W : Finset Word} {A : List X} {adj : X → X → ℕ}
    (edges : ∀ x y, adj x y = overlap W x y) {c : X → ℕ} (h : invariant W A c) :
    invariant W A (score adj c) := by
  intro p hp x
  unfold score
  rw [← Equiv.sum_comp p (fun y : X => ((c y + 11) ^ (adj (p x) y + 1)) % 8191)]
  apply Finset.sum_congr rfl
  intro y _
  simp only [h p hp, edges, overlap_inv W A p hp]

/-- Verify one partition refinement using previously checked coordinate invariants. -/
theorem refine_inv {W : Finset Word} {A : List X} {adj : X → X → ℕ}
    (edges : ∀ x y, adj x y = overlap W x y) {c s d : X → ℕ} (hc : invariant W A c)
    (hs : ∀ x, s x = score adj c x)
    (hd : ∀ x y, c x = c y → s x = s y → d x = d y) : invariant W A d := by
  intro p hp x
  apply hd _ _ (hc p hp x)
  simpa only [hs] using score_inv edges hc p hp x

/-- Closing a stabilizer chain when the invariant labels distinguish all coordinates. -/
theorem all_fixed {W : Finset Word} {A : List X} {c : X → ℕ}
    (hc : invariant W A c) (hi : Function.Injective c) : Nat.card (fixers W A) = 1 := by
  have he : fixers W A = ⊥ := by
    apply eq_bot_iff.mpr
    intro p hp
    change p = 1
    exact Equiv.ext fun x => hi (hc p hp x)
  simp [he]

/-- A coordinate color bounds an orbit. Exhibited group elements attaining every
coordinate of that color give its exact size. -/
theorem peel {W : Finset Word} {A : List X} {c : X → ℕ}
    (hc : invariant W A c) (x : X)
    (witnesses : ∀ y, c y = c x → ∃ p ∈ fixers W A, p x = y) :
    Nat.card (fixers W A) = (Finset.univ.filter fun y : X => c y = c x).card *
      Nat.card (fixers W (x :: A)) := by
  let G := fixers W A
  have orbitEq : MulAction.orbit G x = {y : X | c y = c x} := by
    ext y
    rw [MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨p,rfl⟩; exact hc p.1 p.2 x
    · intro hy
      obtain ⟨p,hp,hy⟩ := witnesses y hy
      exact ⟨⟨p,hp⟩,hy⟩
  let iso : MulAction.stabilizer G x ≃ fixers W (x :: A) := {
    toFun := fun p => ⟨p.1.1,p.1.2.1, by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact p.2
      · exact p.1.2.2 a ha⟩
    invFun := fun p => ⟨⟨p.1,p.2.1, fun a ha => p.2.2 a (List.mem_cons_of_mem _ ha)⟩,
      p.2.2 x (by simp)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have h := (Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G x)).symm
  rw [Nat.card_prod, Nat.card_congr iso, orbitEq] at h
  simpa only [G, Nat.card_eq_fintype_card, Fintype.card_subtype, Set.mem_ofPred_eq] using h

end GolayTerminal

namespace GolayTerminal
open GolayTransport GolayEligibility

def listedRows (m : ℕ) (R : X → Word) : List Word :=
  ((List.finRange 23).filter (fun j => m.testBit j.val)).map R

theorem rows_eq (m : ℕ) (R : X → Word) : (listedRows m R).toFinset = (bitSet 23 m).image R := by
  ext w
  simp [listedRows,bitSet]

def lookup (xs : List ℕ) (x : X) := xs[x.val]?.getD 0
def square (xs : List (List ℕ)) (x y : X) := lookup (xs[x.val]?.getD []) y
def decode (v : ℕ) (x : X) : X := Fin.ofNat 23 ((v >>> (5 * x.val)) % 32)

/-- A permutation and inverse packed into 5-bit entries, one per coordinate. -/
abbrev Move := ℕ × ℕ

def valid (ws : List Word) (A : List X) (p : Move) : Bool :=
  let f := decode p.1
  let g := decode p.2
  (List.finRange 23).all (fun j => decide (g (f j) = j ∧ f (g j) = j)) &&
    A.all (fun a => decide (f a = a)) &&
    ws.all (fun w => decide (w ∘ f ∈ ws ∧ w ∘ g ∈ ws))

theorem valid_sound {ws : List Word} {A : List X} {p : Move} (ok : valid ws A p = true) :
    ∃ σ ∈ fixers ws.toFinset A, ∀ x, σ x = decode p.1 x := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  let σ : Equiv.Perm X := {
    toFun := decode p.1, invFun := decode p.2,
    left_inv := fun j => (ok.1.1 j (List.mem_finRange j)).1,
    right_inv := fun j => (ok.1.1 j (List.mem_finRange j)).2 }
  refine ⟨σ,⟨?_,ok.1.2⟩,fun _ => rfl⟩
  intro w
  simp only [List.mem_toFinset]
  refine ⟨fun hw => (ok.2 w hw).1, fun hw => ?_⟩
  have back : (w ∘ σ) ∘ σ.symm ∈ ws := (ok.2 _ hw).2
  simpa [Function.comp_assoc] using back

def covers (ws : List Word) (A : List X) (c : X → ℕ) (x : X) (ps : List Move) : Bool :=
  ps.all (valid ws A) &&
    (List.finRange 23).all (fun y => decide (c y = c x → y ∈ ps.map (fun p => decode p.1 x)))

theorem covers_sound {ws : List Word} {A : List X} {c : X → ℕ} {x : X} {ps : List Move}
    (h : covers ws A c x ps = true) (y) (hy : c y = c x) :
    ∃ p ∈ fixers ws.toFinset A, p x = y := by
  simp only [covers, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨p,hp,hx⟩ := List.mem_map.mp (h.2 y (List.mem_finRange y) hy)
  obtain ⟨σ,hσ,hact⟩ := valid_sound (h.1 p hp)
  exact ⟨σ,hσ,(hact x).trans hx⟩

def pairOK (W : Finset Word) (adj : X → X → ℕ) :=
  (List.finRange 23).all fun x => (List.finRange 23).all fun y =>
    decide (adj x y = overlap W x y)

theorem pair_sound {W adj} (h : pairOK W adj = true) (x y) : adj x y = overlap W x y :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h x (List.mem_finRange x)) y (List.mem_finRange y))

def classOK (f : X → ℕ) (g : X → ℕ) :=
  (List.finRange 23).all fun x => decide (f x = g x)

theorem class_sound {f g} (h : classOK f g = true) (x) : f x = g x :=
  of_decide_eq_true (List.all_eq_true.mp h x (List.mem_finRange x))

def stepOK (f s d : X → ℕ) :=
  (List.finRange 23).all fun x => (List.finRange 23).all fun y =>
    decide (f x = f y → s x = s y → d x = d y)

theorem step_sound {f s d} (h : stepOK f s d = true) (x y) :
    f x = f y → s x = s y → d x = d y :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h x (List.mem_finRange x)) y (List.mem_finRange y))

end GolayTerminal

namespace GolayCount0
open GolayTerminal GolayEligibility OMA.S_mo_151567

def ws := listedRows 4095 rows0
def adj := square [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1], [1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 7, 4, 4, 4, 4, 4, 4, 4, 4, 2, 4], [0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 4, 7, 2, 4, 4, 4, 4, 4, 4, 4, 4], [1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 4, 2, 7, 4, 4, 4, 4, 4, 4, 4, 4], [0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 4, 4, 4, 7, 4, 2, 4, 4, 4, 4, 4], [1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 4, 4, 4, 4, 7, 4, 2, 4, 4, 4, 4], [1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 4, 4, 4, 2, 4, 7, 4, 4, 4, 4, 4], [1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 4, 4, 4, 4, 2, 4, 7, 4, 4, 4, 4], [0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 4, 4, 4, 4, 4, 4, 4, 7, 4, 4, 4], [0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 4, 4, 4, 4, 4, 4, 4, 4, 7, 4, 2], [0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 2, 4, 4, 4, 4, 4, 4, 4, 4, 7, 4], [1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 4, 4, 4, 4, 4, 4, 4, 4, 2, 4, 7]]
private theorem edges : ∀ x y, adj x y = overlap ws.toFinset x y := pair_sound (W := ws.toFinset) (adj := adj) (by set_option maxRecDepth 100000 in decide +kernel)

def fixed0 : List X := []
def s0_0 := lookup [2310, 2616, 2310, 2616, 2310, 2310, 2310, 2616, 2616, 2616, 2310, 2310, 59784, 59784, 59784, 59784, 59784, 59784, 59784, 59590, 59784, 59784, 59784]
def c0_0 := lookup [0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3]
private theorem inv0_0 : invariant ws.toFinset fixed0 c0_0 :=
  refine_inv edges (initial_inv edges fixed0)
    (class_sound (f := s0_0) (g := score adj (initial adj fixed0)) (by set_option maxRecDepth 100000 in decide +kernel))
    (step_sound (f := initial adj fixed0) (s := s0_0) (d := c0_0) (by set_option maxRecDepth 100000 in decide +kernel))
def s0_1 := lookup [1492, 1670, 1492, 1670, 1466, 1492, 1466, 1670, 1670, 1670, 1492, 1492, 49891, 49891, 49891, 49891, 49891, 49891, 49891, 60520, 49891, 49891, 49891]
def c0_1 := lookup [1, 2, 1, 2, 0, 1, 0, 2, 2, 2, 1, 1, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4]
private theorem inv0_1 : invariant ws.toFinset fixed0 c0_1 :=
  refine_inv edges (inv0_0)
    (class_sound (f := s0_1) (g := score adj (c0_0)) (by set_option maxRecDepth 100000 in decide +kernel))
    (step_sound (f := c0_0) (s := s0_1) (d := c0_1) (by set_option maxRecDepth 100000 in decide +kernel))
def moves0 : List Move := [(20223609478793451453080630196448298, 20223609478793451453080630196448298), (16131627236109393288935721178015968, 22898345830372547220785842257964128)]
private theorem orbit0 : Nat.card (fixers ws.toFinset fixed0) =
    2 * Nat.card (fixers ws.toFinset (4 :: fixed0)) := by
  have law := peel (inv0_1) 4 (covers_sound (ps := moves0) (by set_option maxRecDepth 100000 in decide +kernel))
  have count : (Finset.univ.filter (fun y : X => (c0_1) y = (c0_1) 4)).card = 2 := by set_option maxRecDepth 100000 in decide +kernel
  simpa only [count] using law

def fixed1 : List X := [4]
def s1_0 := lookup [2323, 2629, 2323, 2629, 2791, 2323, 2323, 2629, 2629, 2629, 2323, 2323, 60265, 60265, 59797, 59797, 60265, 60265, 59797, 60071, 60265, 59797, 59797]
def c1_0 := lookup [0, 1, 0, 1, 5, 0, 0, 1, 1, 1, 0, 0, 4, 4, 2, 2, 4, 4, 2, 3, 4, 2, 2]
private theorem inv1_0 : invariant ws.toFinset fixed1 c1_0 :=
  refine_inv edges (initial_inv edges fixed1)
    (class_sound (f := s1_0) (g := score adj (initial adj fixed1)) (by set_option maxRecDepth 100000 in decide +kernel))
    (step_sound (f := initial adj fixed1) (s := s1_0) (d := c1_0) (by set_option maxRecDepth 100000 in decide +kernel))
def s1_1 := lookup [1504, 1708, 1504, 1708, 1768, 1504, 1368, 1708, 1708, 1708, 1504, 1504, 43162, 43162, 49179, 49179, 43162, 43162, 49179, 43861, 43162, 49179, 49179]
def c1_1 := lookup [1, 2, 1, 2, 6, 1, 0, 2, 2, 2, 1, 1, 5, 5, 3, 3, 5, 5, 3, 4, 5, 3, 3]
private theorem inv1_1 : invariant ws.toFinset fixed1 c1_1 :=
  refine_inv edges (inv1_0)
    (class_sound (f := s1_1) (g := score adj (c1_0)) (by set_option maxRecDepth 100000 in decide +kernel))
    (step_sound (f := c1_0) (s := s1_1) (d := c1_1) (by set_option maxRecDepth 100000 in decide +kernel))
def moves1 : List Move := [(18798766185639422715621737933018400, 18798766185639422715621737933018400), (20061351140057725060827399107685634, 23994861350109313157682290671976549), (23994861350109313157682290671976549, 20061351140057725060827399107685634), (20223609478793451453080630196448298, 20223609478793451453080630196448298), (28005708820907033181412343085803819, 19082723783695757060851625202324714)]
private theorem orbit1 : Nat.card (fixers ws.toFinset fixed1) =
    5 * Nat.card (fixers ws.toFinset (0 :: fixed1)) := by
  have law := peel (inv1_1) 0 (covers_sound (ps := moves1) (by set_option maxRecDepth 100000 in decide +kernel))
  have count : (Finset.univ.filter (fun y : X => (c1_1) y = (c1_1) 0)).card = 5 := by set_option maxRecDepth 100000 in decide +kernel
  simpa only [count] using law

def fixed2 : List X := [0, 4]
def s2_0 := lookup [3623, 2655, 2349, 2655, 2817, 2349, 2349, 2655, 2655, 2655, 2349, 2349, 61565, 60291, 61097, 59823, 61565, 61565, 61097, 60097, 60291, 59823, 61097]
def c2_0 := lookup [8, 1, 0, 1, 7, 0, 0, 1, 1, 1, 0, 0, 6, 4, 5, 2, 6, 6, 5, 3, 4, 2, 5]
private theorem inv2_0 : invariant ws.toFinset fixed2 c2_0 :=
  refine_inv edges (initial_inv edges fixed2)
    (class_sound (f := s2_0) (g := score adj (initial adj fixed2)) (by set_option maxRecDepth 100000 in decide +kernel))
    (step_sound (f := initial adj fixed2) (s := s2_0) (d := c2_0) (by set_option maxRecDepth 100000 in decide +kernel))
def s2_1 := lookup [2199, 2025, 1759, 2025, 2045, 1759, 1645, 2025, 1879, 2025, 1737, 1737, 36303, 31030, 29965, 37039, 40772, 36303, 34492, 27260, 31030, 37039, 29965]
def c2_1 := lookup [13, 4, 2, 4, 12, 2, 0, 4, 3, 4, 1, 1, 10, 7, 8, 5, 11, 10, 9, 6, 7, 5, 8]
private theorem inv2_1 : invariant ws.toFinset fixed2 c2_1 :=
  refine_inv edges (inv2_0)
    (class_sound (f := s2_1) (g := score adj (c2_0)) (by set_option maxRecDepth 100000 in decide +kernel))
    (step_sound (f := c2_0) (s := s2_1) (d := c2_1) (by set_option maxRecDepth 100000 in decide +kernel))
def s2_2 := lookup [3307, 2983, 2539, 2979, 3081, 2539, 2315, 2979, 2777, 2983, 2531, 2531, 44952, 38829, 43498, 33486, 46176, 44952, 37590, 42120, 38829, 33486, 43498]
def c2_2 := lookup [14, 5, 2, 4, 13, 2, 0, 4, 3, 5, 1, 1, 11, 8, 9, 6, 12, 11, 10, 7, 8, 6, 9]
private theorem inv2_2 : invariant ws.toFinset fixed2 c2_2 :=
  refine_inv edges (inv2_1)
    (class_sound (f := s2_2) (g := score adj (c2_1)) (by set_option maxRecDepth 100000 in decide +kernel))
    (step_sound (f := c2_1) (s := s2_2) (d := c2_2) (by set_option maxRecDepth 100000 in decide +kernel))
def moves2 : List Move := [(29435622565346244453937714881988640, 29435622565346244453937714881988640), (18798766185639422715621737933018400, 18798766185639422715621737933018400)]
private theorem orbit2 : Nat.card (fixers ws.toFinset fixed2) =
    2 * Nat.card (fixers ws.toFinset (2 :: fixed2)) := by
  have law := peel (inv2_2) 2 (covers_sound (ps := moves2) (by set_option maxRecDepth 100000 in decide +kernel))
  have count : (Finset.univ.filter (fun y : X => (c2_2) y = (c2_2) 2)).card = 2 := by set_option maxRecDepth 100000 in decide +kernel
  simpa only [count] using law

def fixed3 : List X := [2, 0, 4]
def s3_0 := lookup [3662, 2694, 4806, 2694, 2856, 2388, 2388, 2694, 2694, 2694, 2388, 2388, 64022, 62748, 61136, 62280, 61604, 61604, 63554, 60136, 62748, 59862, 63554]
def c3_0 := lookup [11, 1, 12, 1, 10, 0, 0, 1, 1, 1, 0, 0, 9, 7, 4, 6, 5, 5, 8, 3, 7, 2, 8]
private theorem inv3_0 : invariant ws.toFinset fixed3 c3_0 :=
  refine_inv edges (initial_inv edges fixed3)
    (class_sound (f := s3_0) (g := score adj (initial adj fixed3)) (by set_option maxRecDepth 100000 in decide +kernel))
    (step_sound (f := initial adj fixed3) (s := s3_0) (d := c3_0) (by set_option maxRecDepth 100000 in decide +kernel))
def s3_1 := lookup [2571, 2419, 2809, 2435, 2429, 2025, 1969, 2419, 2291, 2163, 2029, 2021, 38882, 34388, 34793, 48121, 44646, 42303, 49715, 34755, 41258, 44811, 45941]
def c3_1 := lookup [20, 6, 21, 7, 19, 2, 0, 6, 5, 4, 3, 1, 18, 14, 10, 13, 12, 11, 17, 9, 15, 8, 16]
private theorem inv3_1 : invariant ws.toFinset fixed3 c3_1 :=
  refine_inv edges (inv3_0)
    (class_sound (f := s3_1) (g := score adj (c3_0)) (by set_option maxRecDepth 100000 in decide +kernel))
    (step_sound (f := c3_0) (s := s3_1) (d := c3_1) (by set_option maxRecDepth 100000 in decide +kernel))
def s3_2 := lookup [5078, 4734, 5554, 4850, 4770, 3876, 3752, 4794, 4516, 4162, 3954, 3786, 45177, 38068, 47106, 42696, 41935, 49784, 39391, 37815, 33596, 50667, 36781]
def c3_2 := lookup [21, 6, 22, 8, 20, 2, 0, 7, 5, 4, 3, 1, 19, 15, 11, 14, 13, 12, 18, 10, 16, 9, 17]
private theorem inv3_2 : invariant ws.toFinset fixed3 c3_2 :=
  refine_inv edges (inv3_1)
    (class_sound (f := s3_2) (g := score adj (c3_1)) (by set_option maxRecDepth 100000 in decide +kernel))
    (step_sound (f := c3_1) (s := s3_2) (d := c3_2) (by set_option maxRecDepth 100000 in decide +kernel))
private theorem last : Nat.card (fixers ws.toFinset fixed3) = 1 :=
  all_fixed (inv3_2) (by set_option maxRecDepth 100000 in decide +kernel)

theorem exact_order : basisOrder golay (bitSet 23 4095) = 20 := by
  have spec (w : Word) := marked0 w
  rw [basisOrder_eq_card _ ws.toFinset (fun w => by simpa only [ws,rows_eq] using spec w)]
  change Nat.card (fixers ws.toFinset fixed0) = _
  rw [orbit0]
  change 2 * (Nat.card (fixers ws.toFinset fixed1)) = 20
  rw [orbit1]
  change 2 * (5 * (Nat.card (fixers ws.toFinset fixed2))) = 20
  rw [orbit2]
  change 2 * (5 * (2 * (Nat.card (fixers ws.toFinset fixed3)))) = 20
  rw [last]

end GolayCount0

namespace GolayCount1
open GolayTerminal GolayEligibility OMA.S_mo_151567

def ws := listedRows 34815 rows1
def adj := square [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1], [0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 7, 4, 4, 4, 1, 4, 6, 4, 4, 4, 4, 4], [1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 4, 7, 4, 4, 0, 4, 6, 4, 4, 4, 4, 4], [0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 4, 4, 7, 4, 1, 4, 6, 4, 4, 4, 4, 4], [1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 4, 4, 4, 7, 0, 4, 6, 4, 4, 4, 4, 4], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1], [1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 4, 4, 4, 4, 1, 7, 6, 4, 4, 4, 4, 4], [1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 6, 6, 6, 6, 1, 6, 11, 6, 6, 6, 6, 6], [1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 4, 4, 4, 4, 0, 4, 6, 7, 4, 4, 4, 4], [0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 4, 4, 4, 4, 0, 4, 6, 4, 7, 4, 4, 4], [0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 4, 4, 4, 4, 0, 4, 6, 4, 4, 7, 4, 4], [0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 4, 4, 1, 4, 6, 4, 4, 4, 7, 4], [1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 4, 4, 4, 4, 1, 4, 6, 4, 4, 4, 4, 7]]
private theorem edges : ∀ x y, adj x y = overlap ws.toFinset x y := pair_sound (W := ws.toFinset) (adj := adj) (by set_option maxRecDepth 100000 in decide +kernel)

def fixed0 : List X := []
def s0_0 := lookup [2470, 2470, 2776, 2776, 2470, 2470, 2776, 3538, 2470, 2776, 2776, 55756, 55756, 55756, 55756, 2470, 55756, 9510, 55756, 55756, 55756, 55756, 55756]
def c0_0 := lookup [0, 0, 1, 1, 0, 0, 1, 2, 0, 1, 1, 3, 3, 3, 3, 0, 3, 4, 3, 3, 3, 3, 3]
private theorem inv0_0 : invariant ws.toFinset fixed0 c0_0 :=
  refine_inv edges (initial_inv edges fixed0)
    (class_sound (f := s0_0) (g := score adj (initial adj fixed0)) (by set_option maxRecDepth 100000 in decide +kernel))
    (step_sound (f := initial adj fixed0) (s := s0_0) (d := c0_0) (by set_option maxRecDepth 100000 in decide +kernel))
def moves0 : List Move := [(17344575545849420684173461984446500, 17344575545849420684173461984446500), (15026123067490890893198257148726273, 15026123067490890893198257148726273), (16040395807998713323199453442676992, 18724918305770335117582061747375584), (14953943738240004541196049205896193, 14953943738240004541196049205896193), (23827412520512366842482421806606821, 14867549137898613980758077962790056)]
private theorem orbit0 : Nat.card (fixers ws.toFinset fixed0) =
    5 * Nat.card (fixers ws.toFinset (2 :: fixed0)) := by
  have law := peel (inv0_0) 2 (covers_sound (ps := moves0) (by set_option maxRecDepth 100000 in decide +kernel))
  have count : (Finset.univ.filter (fun y : X => (c0_0) y = (c0_0) 2)).card = 5 := by set_option maxRecDepth 100000 in decide +kernel
  simpa only [count] using law

def fixed1 : List X := [2]
def s1_0 := lookup [2483, 2483, 3257, 2789, 2483, 2483, 2789, 3551, 2483, 2789, 2789, 56237, 56237, 55769, 55769, 2483, 56237, 9991, 56237, 55769, 56237, 56237, 55769]
def c1_0 := lookup [0, 0, 6, 1, 0, 0, 1, 2, 0, 1, 1, 4, 4, 3, 3, 0, 4, 5, 4, 3, 4, 4, 3]
private theorem inv1_0 : invariant ws.toFinset fixed1 c1_0 :=
  refine_inv edges (initial_inv edges fixed1)
    (class_sound (f := s1_0) (g := score adj (initial adj fixed1)) (by set_option maxRecDepth 100000 in decide +kernel))
    (step_sound (f := initial adj fixed1) (s := s1_0) (d := c1_0) (by set_option maxRecDepth 100000 in decide +kernel))
def moves1 : List Move := [(17376584965859350892253961890400261, 25414389742985783406692090755778721), (17621116501015388438247519510792463, 18836799612508464654509695658395781), (18836799612508464654509695658395781, 17621116501015388438247519510792463), (17344575545849420684173461984446500, 17344575545849420684173461984446500)]
private theorem orbit1 : Nat.card (fixers ws.toFinset fixed1) =
    4 * Nat.card (fixers ws.toFinset (3 :: fixed1)) := by
  have law := peel (inv1_0) 3 (covers_sound (ps := moves1) (by set_option maxRecDepth 100000 in decide +kernel))
  have count : (Finset.univ.filter (fun y : X => (c1_0) y = (c1_0) 3)).card = 4 := by set_option maxRecDepth 100000 in decide +kernel
  simpa only [count] using law

def fixed2 : List X := [3, 2]
def s2_0 := lookup [2509, 2509, 3283, 4089, 2509, 2509, 2815, 3577, 2509, 2815, 2815, 56263, 57537, 57069, 55795, 2509, 56263, 11291, 57537, 57069, 56263, 57537, 57069]
def c2_0 := lookup [0, 0, 8, 9, 0, 0, 1, 2, 0, 1, 1, 4, 6, 5, 3, 0, 4, 7, 6, 5, 4, 6, 5]
private theorem inv2_0 : invariant ws.toFinset fixed2 c2_0 :=
  refine_inv edges (initial_inv edges fixed2)
    (class_sound (f := s2_0) (g := score adj (initial adj fixed2)) (by set_option maxRecDepth 100000 in decide +kernel))
    (step_sound (f := initial adj fixed2) (s := s2_0) (d := c2_0) (by set_option maxRecDepth 100000 in decide +kernel))
def s2_1 := lookup [1922, 1922, 2424, 2552, 1918, 1922, 2122, 2834, 1918, 2122, 2122, 27650, 37408, 32983, 27594, 1918, 27650, 29849, 37408, 32983, 27650, 37408, 32983]
def c2_1 := lookup [1, 1, 9, 10, 0, 1, 2, 3, 0, 2, 2, 5, 7, 6, 4, 0, 5, 8, 7, 6, 5, 7, 6]
private theorem inv2_1 : invariant ws.toFinset fixed2 c2_1 :=
  refine_inv edges (inv2_0)
    (class_sound (f := s2_1) (g := score adj (c2_0)) (by set_option maxRecDepth 100000 in decide +kernel))
    (step_sound (f := c2_0) (s := s2_1) (d := c2_1) (by set_option maxRecDepth 100000 in decide +kernel))
def moves2 : List Move := [(29435622565346244453937714881988640, 29435622565346244453937714881988640), (17376584965859350892253961890400261, 25414389742985783406692090755778721), (25414389742985783406692090755778721, 17376584965859350892253961890400261)]
private theorem orbit2 : Nat.card (fixers ws.toFinset fixed2) =
    3 * Nat.card (fixers ws.toFinset (4 :: fixed2)) := by
  have law := peel (inv2_1) 4 (covers_sound (ps := moves2) (by set_option maxRecDepth 100000 in decide +kernel))
  have count : (Finset.univ.filter (fun y : X => (c2_1) y = (c2_1) 4)).card = 3 := by set_option maxRecDepth 100000 in decide +kernel
  simpa only [count] using law

def fixed3 : List X := [4, 3, 2]
def s3_0 := lookup [2548, 2548, 3322, 4128, 4966, 2548, 2854, 3616, 2548, 2854, 2854, 56302, 59994, 59526, 55834, 2548, 58720, 13748, 57576, 59526, 58720, 57576, 57108]
def c3_0 := lookup [0, 0, 11, 12, 13, 0, 1, 2, 0, 1, 1, 4, 9, 8, 3, 0, 7, 10, 6, 8, 7, 6, 5]
private theorem inv3_0 : invariant ws.toFinset fixed3 c3_0 :=
  refine_inv edges (initial_inv edges fixed3)
    (class_sound (f := s3_0) (g := score adj (initial adj fixed3)) (by set_option maxRecDepth 100000 in decide +kernel))
    (step_sound (f := initial adj fixed3) (s := s3_0) (d := c3_0) (by set_option maxRecDepth 100000 in decide +kernel))
def s3_1 := lookup [2277, 2283, 2995, 3141, 3015, 2271, 2573, 3375, 2267, 2567, 2579, 36929, 41823, 48167, 36753, 2267, 39234, 26306, 46813, 48167, 39234, 46813, 42268]
def c3_1 := lookup [2, 3, 16, 17, 18, 1, 5, 7, 0, 4, 6, 9, 14, 13, 8, 0, 12, 15, 11, 13, 12, 11, 10]
private theorem inv3_1 : invariant ws.toFinset fixed3 c3_1 :=
  refine_inv edges (inv3_0)
    (class_sound (f := s3_1) (g := score adj (c3_0)) (by set_option maxRecDepth 100000 in decide +kernel))
    (step_sound (f := c3_0) (s := s3_1) (d := c3_1) (by set_option maxRecDepth 100000 in decide +kernel))
def s3_2 := lookup [3596, 3628, 4728, 4914, 4638, 3566, 4144, 5548, 3540, 4108, 4182, 35722, 40464, 40425, 41972, 3540, 35407, 40535, 42914, 40413, 35415, 42910, 39678]
def c3_2 := lookup [2, 3, 19, 20, 21, 1, 5, 7, 0, 4, 6, 9, 17, 16, 8, 0, 13, 18, 12, 15, 14, 11, 10]
private theorem inv3_2 : invariant ws.toFinset fixed3 c3_2 :=
  refine_inv edges (inv3_1)
    (class_sound (f := s3_2) (g := score adj (c3_1)) (by set_option maxRecDepth 100000 in decide +kernel))
    (step_sound (f := c3_1) (s := s3_2) (d := c3_2) (by set_option maxRecDepth 100000 in decide +kernel))
def s3_3 := lookup [4028, 4068, 5422, 5722, 5548, 4040, 4668, 6160, 3962, 4532, 4768, 43829, 48729, 46247, 49911, 3922, 48620, 35068, 43554, 43013, 48109, 51191, 47791]
def c3_3 := lookup [3, 4, 20, 21, 22, 2, 6, 8, 1, 5, 7, 10, 18, 17, 9, 0, 14, 19, 13, 16, 15, 12, 11]
private theorem inv3_3 : invariant ws.toFinset fixed3 c3_3 :=
  refine_inv edges (inv3_2)
    (class_sound (f := s3_3) (g := score adj (c3_2)) (by set_option maxRecDepth 100000 in decide +kernel))
    (step_sound (f := c3_2) (s := s3_3) (d := c3_3) (by set_option maxRecDepth 100000 in decide +kernel))
private theorem last : Nat.card (fixers ws.toFinset fixed3) = 1 :=
  all_fixed (inv3_3) (by set_option maxRecDepth 100000 in decide +kernel)

theorem exact_order : basisOrder golay (bitSet 23 34815) = 60 := by
  have spec (w : Word) := marked1 w
  rw [basisOrder_eq_card _ ws.toFinset (fun w => by simpa only [ws,rows_eq] using spec w)]
  change Nat.card (fixers ws.toFinset fixed0) = _
  rw [orbit0]
  change 5 * (Nat.card (fixers ws.toFinset fixed1)) = 60
  rw [orbit1]
  change 5 * (4 * (Nat.card (fixers ws.toFinset fixed2))) = 60
  rw [orbit2]
  change 5 * (4 * (3 * (Nat.card (fixers ws.toFinset fixed3)))) = 60
  rw [last]

end GolayCount1

namespace GolayCount2
open GolayTerminal GolayEligibility OMA.S_mo_151567

def ws := listedRows 1057791 rows2
def adj := square [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1], [0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 7, 4, 4, 0, 4, 4, 4, 4, 4, 4, 1, 4, 4], [0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 4, 7, 4, 1, 4, 4, 4, 4, 4, 4, 0, 4, 4], [1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 4, 4, 7, 0, 4, 4, 4, 4, 4, 4, 1, 4, 4], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1], [1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 4, 0, 7, 4, 4, 4, 4, 4, 1, 4, 4], [0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 4, 4, 4, 1, 4, 7, 4, 4, 4, 4, 1, 4, 4], [1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 4, 4, 4, 1, 4, 4, 7, 4, 4, 4, 1, 4, 4], [1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 4, 4, 4, 1, 4, 4, 4, 7, 4, 4, 0, 4, 4], [1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 4, 4, 4, 0, 4, 4, 4, 4, 7, 4, 0, 4, 4], [0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 4, 4, 4, 0, 4, 4, 4, 4, 4, 7, 0, 4, 4], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0], [0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 4, 4, 4, 1, 4, 4, 4, 4, 4, 4, 1, 7, 4], [1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 4, 4, 4, 1, 4, 4, 4, 4, 4, 4, 0, 4, 7]]
private theorem edges : ∀ x y, adj x y = overlap ws.toFinset x y := pair_sound (W := ws.toFinset) (adj := adj) (by set_option maxRecDepth 100000 in decide +kernel)

def fixed0 : List X := []
def s0_0 := lookup [2310, 2310, 2310, 2310, 2310, 2310, 2310, 2310, 3840, 2310, 59590, 59590, 59590, 2310, 59590, 59590, 59590, 59590, 59590, 59590, 2310, 59590, 59590]
def c0_0 := lookup [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 0, 2, 2]
private theorem inv0_0 : invariant ws.toFinset fixed0 c0_0 :=
  refine_inv edges (initial_inv edges fixed0)
    (class_sound (f := s0_0) (g := score adj (initial adj fixed0)) (by set_option maxRecDepth 100000 in decide +kernel))
    (step_sound (f := initial adj fixed0) (s := s0_0) (d := c0_0) (by set_option maxRecDepth 100000 in decide +kernel))
def moves0 : List Move := [(15991875873210753182883377862580288, 23990701565298465647347311639135520), (22720524402252294406493875930830977, 15018430704011304815458855692149773), (22721867604817310652638800699890306, 19919013182249938500368765213180038), (21460476029395834496681925077539107, 14899275224189747761729960012684933), (21461828013332850919956374463092772, 23817312324958977760330814039838758), (14953907865794410790740491018475749, 23959053905181103039294088032986247), (18826580569059066421630606929859814, 24071910708914536070462009387913510), (13467982484890738062126245824862311, 20208309622684765377816905546502388), (22742115505596623914147523428784233, 23999849097254808496640606828794149), (22558266632986677041343368486066829, 24056812897283162395946079403774373), (21470660524654909417292511432579156, 20201690562933801625752255450973421)]
private theorem orbit0 : Nat.card (fixers ws.toFinset fixed0) =
    11 * Nat.card (fixers ws.toFinset (0 :: fixed0)) := by
  have law := peel (inv0_0) 0 (covers_sound (ps := moves0) (by set_option maxRecDepth 100000 in decide +kernel))
  have count : (Finset.univ.filter (fun y : X => (c0_0) y = (c0_0) 0)).card = 11 := by set_option maxRecDepth 100000 in decide +kernel
  simpa only [count] using law

def fixed1 : List X := [0]
def s1_0 := lookup [2791, 2323, 2323, 2323, 2323, 2323, 2323, 2323, 3853, 2323, 59603, 59603, 60071, 2323, 60071, 59603, 60071, 60071, 60071, 59603, 2323, 59603, 60071]
def c1_0 := lookup [4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 2, 3, 0, 3, 2, 3, 3, 3, 2, 0, 2, 3]
private theorem inv1_0 : invariant ws.toFinset fixed1 c1_0 :=
  refine_inv edges (initial_inv edges fixed1)
    (class_sound (f := s1_0) (g := score adj (initial adj fixed1)) (by set_option maxRecDepth 100000 in decide +kernel))
    (step_sound (f := initial adj fixed1) (s := s1_0) (d := c1_0) (by set_option maxRecDepth 100000 in decide +kernel))
def moves1 : List Move := [(18953266055505896674957308597802080, 23986066868006311163666926073319840), (18798766185639422715621737933018400, 18798766185639422715621737933018400), (16040002031390957823631572069488768, 18793378820073789334320317222526368), (15991875873210753182883377862580288, 23990701565298465647347311639135520), (21217092183096151858853658757470272, 23776670405336378477487114921870976)]
private theorem orbit1 : Nat.card (fixers ws.toFinset fixed1) =
    5 * Nat.card (fixers ws.toFinset (10 :: fixed1)) := by
  have law := peel (inv1_0) 10 (covers_sound (ps := moves1) (by set_option maxRecDepth 100000 in decide +kernel))
  have count : (Finset.univ.filter (fun y : X => (c1_0) y = (c1_0) 10)).card = 5 := by set_option maxRecDepth 100000 in decide +kernel
  simpa only [count] using law

def fixed2 : List X := [10, 0]
def s2_0 := lookup [2817, 2349, 3935, 2349, 3935, 3935, 2349, 3935, 5465, 3935, 60749, 60786, 61254, 2349, 61254, 60786, 61254, 61254, 61254, 60786, 3935, 60786, 61254]
def c2_0 := lookup [5, 0, 1, 0, 1, 1, 0, 1, 2, 1, 6, 3, 4, 0, 4, 3, 4, 4, 4, 3, 1, 3, 4]
private theorem inv2_0 : invariant ws.toFinset fixed2 c2_0 :=
  refine_inv edges (initial_inv edges fixed2)
    (class_sound (f := s2_0) (g := score adj (initial adj fixed2)) (by set_option maxRecDepth 100000 in decide +kernel))
    (step_sound (f := initial adj fixed2) (s := s2_0) (d := c2_0) (by set_option maxRecDepth 100000 in decide +kernel))
def moves2 : List Move := [(21218795363582428814624398509286432, 24147932414458226913858045745745952), (18953266055505896674957308597802080, 23986066868006311163666926073319840), (21380963418346505387487474993894592, 22520583558133344086781787334987872), (19034225246183716226117327816598944, 22926075679934490905523198633283776)]
private theorem orbit2 : Nat.card (fixers ws.toFinset fixed2) =
    4 * Nat.card (fixers ws.toFinset (1 :: fixed2)) := by
  have law := peel (inv2_0) 1 (covers_sound (ps := moves2) (by set_option maxRecDepth 100000 in decide +kernel))
  have count : (Finset.univ.filter (fun y : X => (c2_0) y = (c2_0) 1)).card = 4 := by set_option maxRecDepth 100000 in decide +kernel
  simpa only [count] using law

def fixed3 : List X := [1, 10, 0]
def s3_0 := lookup [2856, 4806, 3974, 2388, 3974, 3974, 2388, 3974, 5504, 3974, 60788, 63243, 63711, 2388, 63711, 60825, 61293, 63711, 61293, 63243, 3974, 63243, 61293]
def c3_0 := lookup [7, 9, 1, 0, 1, 1, 0, 1, 2, 1, 8, 5, 6, 0, 6, 3, 4, 6, 4, 5, 1, 5, 4]
private theorem inv3_0 : invariant ws.toFinset fixed3 c3_0 :=
  refine_inv edges (initial_inv edges fixed3)
    (class_sound (f := s3_0) (g := score adj (initial adj fixed3)) (by set_option maxRecDepth 100000 in decide +kernel))
    (step_sound (f := initial adj fixed3) (s := s3_0) (d := c3_0) (by set_option maxRecDepth 100000 in decide +kernel))
def s3_1 := lookup [2085, 2249, 1983, 1797, 1979, 1979, 1797, 1979, 3179, 1983, 40558, 35305, 39716, 1797, 39716, 29894, 29936, 39716, 29936, 35305, 1983, 35305, 29936]
def c3_1 := lookup [8, 10, 2, 0, 1, 1, 0, 1, 3, 2, 9, 6, 7, 0, 7, 4, 5, 7, 5, 6, 2, 6, 5]
private theorem inv3_1 : invariant ws.toFinset fixed3 c3_1 :=
  refine_inv edges (inv3_0)
    (class_sound (f := s3_1) (g := score adj (c3_0)) (by set_option maxRecDepth 100000 in decide +kernel))
    (step_sound (f := c3_0) (s := s3_1) (d := c3_1) (by set_option maxRecDepth 100000 in decide +kernel))
def moves3 : List Move := [(29435622565346244453937714881988640, 29435622565346244453937714881988640), (21218795363582428814624398509286432, 24147932414458226913858045745745952), (24147932414458226913858045745745952, 21218795363582428814624398509286432)]
private theorem orbit3 : Nat.card (fixers ws.toFinset fixed3) =
    3 * Nat.card (fixers ws.toFinset (3 :: fixed3)) := by
  have law := peel (inv3_1) 3 (covers_sound (ps := moves3) (by set_option maxRecDepth 100000 in decide +kernel))
  have count : (Finset.univ.filter (fun y : X => (c3_1) y = (c3_1) 3)).card = 3 := by set_option maxRecDepth 100000 in decide +kernel
  simpa only [count] using law

def fixed4 : List X := [3, 1, 10, 0]
def s4_0 := lookup [2908, 4858, 4026, 6340, 4026, 4026, 2440, 4026, 5556, 4026, 60840, 67195, 67663, 2440, 63763, 64777, 65245, 63763, 65245, 67195, 4026, 63295, 61345]
def c4_0 := lookup [10, 12, 1, 13, 1, 1, 0, 1, 2, 1, 11, 8, 9, 0, 5, 6, 7, 5, 7, 8, 1, 4, 3]
private theorem inv4_0 : invariant ws.toFinset fixed4 c4_0 :=
  refine_inv edges (initial_inv edges fixed4)
    (class_sound (f := s4_0) (g := score adj (initial adj fixed4)) (by set_option maxRecDepth 100000 in decide +kernel))
    (step_sound (f := initial adj fixed4) (s := s4_0) (d := c4_0) (by set_option maxRecDepth 100000 in decide +kernel))
def s4_1 := lookup [2443, 2629, 2363, 2869, 2375, 2383, 2031, 2367, 3807, 2379, 43949, 44683, 38319, 2031, 39094, 43045, 35708, 39094, 35708, 44683, 2371, 33489, 33557]
def c4_1 := lookup [15, 17, 1, 18, 4, 6, 0, 2, 7, 5, 16, 13, 14, 0, 10, 11, 12, 10, 12, 13, 3, 9, 8]
private theorem inv4_1 : invariant ws.toFinset fixed4 c4_1 :=
  refine_inv edges (inv4_0)
    (class_sound (f := s4_1) (g := score adj (c4_0)) (by set_option maxRecDepth 100000 in decide +kernel))
    (step_sound (f := c4_0) (s := s4_1) (d := c4_1) (by set_option maxRecDepth 100000 in decide +kernel))
def s4_2 := lookup [3903, 4139, 3653, 4449, 3743, 3813, 3231, 3681, 6207, 3777, 44518, 48089, 48190, 3231, 47798, 50098, 42991, 47802, 43003, 48081, 3711, 43386, 50066]
def c4_2 := lookup [18, 20, 1, 21, 4, 6, 0, 2, 7, 5, 19, 16, 17, 0, 10, 12, 13, 11, 14, 15, 3, 9, 8]
private theorem inv4_2 : invariant ws.toFinset fixed4 c4_2 :=
  refine_inv edges (inv4_1)
    (class_sound (f := s4_2) (g := score adj (c4_1)) (by set_option maxRecDepth 100000 in decide +kernel))
    (step_sound (f := c4_1) (s := s4_2) (d := c4_2) (by set_option maxRecDepth 100000 in decide +kernel))
def s4_3 := lookup [4428, 4784, 4176, 5242, 4230, 4406, 3492, 4154, 7030, 4310, 44603, 44615, 47153, 3538, 46777, 41280, 46902, 49535, 46395, 41385, 4150, 42203, 48871]
def c4_3 := lookup [19, 21, 2, 22, 5, 7, 0, 3, 8, 6, 20, 17, 18, 1, 11, 13, 14, 12, 15, 16, 4, 10, 9]
private theorem inv4_3 : invariant ws.toFinset fixed4 c4_3 :=
  refine_inv edges (inv4_2)
    (class_sound (f := s4_3) (g := score adj (c4_2)) (by set_option maxRecDepth 100000 in decide +kernel))
    (step_sound (f := c4_2) (s := s4_3) (d := c4_3) (by set_option maxRecDepth 100000 in decide +kernel))
private theorem last : Nat.card (fixers ws.toFinset fixed4) = 1 :=
  all_fixed (inv4_3) (by set_option maxRecDepth 100000 in decide +kernel)

theorem exact_order : basisOrder golay (bitSet 23 1057791) = 660 := by
  have spec (w : Word) := marked2 w
  rw [basisOrder_eq_card _ ws.toFinset (fun w => by simpa only [ws,rows_eq] using spec w)]
  change Nat.card (fixers ws.toFinset fixed0) = _
  rw [orbit0]
  change 11 * (Nat.card (fixers ws.toFinset fixed1)) = 660
  rw [orbit1]
  change 11 * (5 * (Nat.card (fixers ws.toFinset fixed2))) = 660
  rw [orbit2]
  change 11 * (5 * (4 * (Nat.card (fixers ws.toFinset fixed3)))) = 660
  rw [orbit3]
  change 11 * (5 * (4 * (3 * (Nat.card (fixers ws.toFinset fixed4))))) = 660
  rw [last]

end GolayCount2

theorem OMA.solution : type_of% @OMA.S_mo_151567.main :=
  GolayTransport.suffice_terminal_orders GolayCount0.exact_order
    GolayCount1.exact_order GolayCount2.exact_order
