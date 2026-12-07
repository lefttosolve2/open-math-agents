import OMAStatements.S_mo_104373
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Zorn

/-!
# Disproof of MathOverflow 104373 (Questions 1 and 2)

We construct a single counterexample on the separable complex Hilbert space `H = ℓ²(ℕ, ℂ)` that
simultaneously refutes Question 1 for `AW*`-algebras, Question 1 for monotone complete
`C*`-algebras, and Question 2 for monotone complete `C*`-algebras:

1. Let `RegOpen` be the complete Boolean algebra of regular open subsets of `ℝ`. Interleave an
   injective enumeration of `ℚ` on the even indices `2m` with an injective enumeration of
   `{q + √2 : q ∈ ℚ, q + √2 > 0}` on the odd indices `2m + 1`, and for each `k : ℕ` extend the
   regular-open neighborhood filter of the `k`-th point `ptSeq k` to a Boolean ultrafilter `uf k`
   on `RegOpen`.
2. Each `U : RegOpen` defines a diagonal projection `projOp U` on `ℓ²(ℕ, ℂ)` with `k`-th diagonal
   entry `1` if `U ∈ uf k` and `0` otherwise. Let `algA` be the operator-norm closure of the
   unital `⋆`-subalgebra of finite `RegOpen`-partition step operators. Because `RegOpen` is a
   complete Boolean algebra and `ptSeq` is dense in `ℝ`, `algA` is a commutative monotone complete
   `C*`-algebra (via spectral cuts in `RegOpen`) and a commutative `AW*`-algebra (via open support
   projections).
3. Since the points `ptSeq k` are pairwise distinct, `sotClosure algA` contains all bounded
   diagonal operators on `ℓ²(ℕ, ℂ)`. Since every nonempty open set contains arbitrarily large
   even indices, `‖a‖ ≤ ‖a + c‖` for all `a ∈ algA` and all `c₀`-diagonal operators `c`. Hence
   `algB = algA + c₀(ℕ)` is a norm-closed unital `C*`-subalgebra with
   `1 ∈ algA ⊆ algB ⊆ sotClosure algA`, and `φ(a + c) = a` is a `⋆`-epimorphism onto `algA` with
   `φ² = φ`.
4. The norm-bounded monotone increasing pairwise commuting sequence `xNet n` of finite even-index
   indicator projections in `c₀(ℕ) ⊆ algB_sa` converges strongly to the full even-index projection
   `xLim ∈ sotClosure algA \ algB` (it cannot lie in `algB` because both even and odd indices are
   dense in `(0, ∞)`). Since `φ(xNet n) = 0` for all `n`, both the least upper bound `y` of
   `{φ(xNet n)}` in the unique MASA `C = algA` of `algA` and the strong limit `z` of `{φ(xNet n)}`
   equal `0`.
5. For `b₀ = projOp (-∞, 0) ∈ algA ⊆ algB`, every odd index `2m + 1` has `ptSeq (2m + 1) > 0`, so
   `(-∞, 0) ∉ uf (2m + 1)` and therefore `xLim - b₀ ≥ 0`. However, `φ̃(xLim - b₀) = -b₀`, which is
   strictly negative on the basis vector at the even index `k₀` with `ptSeq k₀ = -1 ∈ (-∞, 0)`.
   Thus `φ̃` fails even `1`-positivity and hence fails `2`-positivity on `diag(xLim - b₀, 0)`.
-/

namespace Mo104373Proof

open Filter Topology OMA.S_mo_104373

/-! ### Section 1: The complete Boolean algebra of regular open sets in `ℝ` -/

/-- A regular open subset of `ℝ`, i.e., an open set `U` satisfying `interior (closure U) = U`. -/
structure RegOpen where
  carrier : Set ℝ
  isOpen' : IsOpen carrier
  reg' : interior (closure carrier) = carrier

lemma RegOpen.ext {U V : RegOpen} (h : U.carrier = V.carrier) : U = V := by
  cases U
  cases V
  cases h
  rfl

instance : PartialOrder RegOpen where
  le U V := U.carrier ⊆ V.carrier
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h₁ h₂ := RegOpen.ext (Set.Subset.antisymm h₁ h₂)

/-- The empty regular open set. -/
def RegOpen.bot : RegOpen where
  carrier := ∅
  isOpen' := isOpen_empty
  reg' := by simp

/-- The full regular open set `ℝ`. -/
def RegOpen.top : RegOpen where
  carrier := Set.univ
  isOpen' := isOpen_univ
  reg' := by simp

/-- Meet `U ∩ V` of two regular open sets. -/
def RegOpen.inf (U V : RegOpen) : RegOpen where
  carrier := U.carrier ∩ V.carrier
  isOpen' := U.isOpen'.inter V.isOpen'
  reg' := by
    apply Set.Subset.antisymm
    · intro x hx
      have hU : x ∈ interior (closure U.carrier) :=
        interior_mono (closure_mono Set.inter_subset_left) hx
      have hV : x ∈ interior (closure V.carrier) :=
        interior_mono (closure_mono Set.inter_subset_right) hx
      rw [U.reg'] at hU
      rw [V.reg'] at hV
      exact ⟨hU, hV⟩
    · exact (U.isOpen'.inter V.isOpen').subset_interior_closure

/-- Pseudocomplement `interior (Uᶜ)` in `RegOpen`. -/
def RegOpen.compl (U : RegOpen) : RegOpen where
  carrier := interior U.carrierᶜ
  isOpen' := isOpen_interior
  reg' := by
    apply Set.Subset.antisymm
    · have h1 : closure (interior U.carrierᶜ) = U.carrierᶜ := by
        rw [interior_compl, closure_compl, U.reg']
      rw [h1]
    · exact isOpen_interior.subset_interior_closure

/-- Arbitrary supremum `interior (closure (⋃ U ∈ ℱ, U))` in `RegOpen`. -/
def RegOpen.sSup (ℱ : Set RegOpen) : RegOpen where
  carrier := interior (closure (⋃ U ∈ ℱ, U.carrier))
  isOpen' := isOpen_interior
  reg' := by
    apply Set.Subset.antisymm
    · exact interior_mono
        (isClosed_closure.closure_subset_iff.mpr interior_subset)
    · exact isOpen_interior.subset_interior_closure

lemma RegOpen.bot_le (U : RegOpen) : RegOpen.bot ≤ U := Set.empty_subset _

lemma RegOpen.le_top (U : RegOpen) : U ≤ RegOpen.top := Set.subset_univ _

lemma RegOpen.inf_le_left (U V : RegOpen) : U.inf V ≤ U := Set.inter_subset_left

lemma RegOpen.inf_le_right (U V : RegOpen) : U.inf V ≤ V := Set.inter_subset_right

lemma RegOpen.le_inf {W U V : RegOpen} (hU : W ≤ U) (hV : W ≤ V) : W ≤ U.inf V :=
  Set.subset_inter hU hV

lemma RegOpen.inf_comm (U V : RegOpen) : U.inf V = V.inf U :=
  RegOpen.ext (Set.inter_comm _ _)

lemma RegOpen.inf_idem (U : RegOpen) : U.inf U = U :=
  RegOpen.ext (Set.inter_self _)

lemma RegOpen.inf_compl (U : RegOpen) : U.inf U.compl = RegOpen.bot := by
  apply RegOpen.ext
  apply Set.eq_empty_of_forall_notMem
  intro x ⟨hxU, hxC⟩
  exact (interior_subset hxC) hxU

lemma RegOpen.le_compl_iff {U V : RegOpen} : U ≤ V.compl ↔ U.inf V = RegOpen.bot := by
  constructor
  · intro h
    apply RegOpen.ext
    apply Set.eq_empty_of_forall_notMem
    intro x ⟨hxU, hxV⟩
    exact (interior_subset (h hxU)) hxV
  · intro h
    have hsub : U.carrier ⊆ V.carrierᶜ := by
      intro x hxU hxV
      have hmem : x ∈ (U.inf V).carrier := ⟨hxU, hxV⟩
      rw [h] at hmem
      exact hmem
    exact U.isOpen'.subset_interior_iff.mpr hsub

lemma RegOpen.le_sSup {ℱ : Set RegOpen} {U : RegOpen} (hU : U ∈ ℱ) :
    U ≤ RegOpen.sSup ℱ :=
  U.isOpen'.subset_interior_iff.mpr
    (Set.Subset.trans (Set.subset_biUnion_of_mem hU) subset_closure)

lemma RegOpen.sSup_le {ℱ : Set RegOpen} {W : RegOpen} (hW : ∀ U ∈ ℱ, U ≤ W) :
    RegOpen.sSup ℱ ≤ W := by
  have h1 : (⋃ U ∈ ℱ, U.carrier) ⊆ W.carrier := Set.iUnion₂_subset hW
  have h2 : interior (closure (⋃ U ∈ ℱ, U.carrier)) ⊆ interior (closure W.carrier) :=
    interior_mono (closure_mono h1)
  rwa [W.reg'] at h2

lemma RegOpen.ne_bot_iff {U : RegOpen} : U ≠ RegOpen.bot ↔ U.carrier.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  exact ⟨fun h he => h (RegOpen.ext he), fun h he => h (congrArg RegOpen.carrier he)⟩

/-- Any nonempty open interval `(a, b)` in `ℝ` is regular open. -/
def regOpenIoo (a b : ℝ) (hab : a < b) : RegOpen where
  carrier := Set.Ioo a b
  isOpen' := isOpen_Ioo
  reg' := by rw [closure_Ioo hab.ne, interior_Icc]

/-- The regular open half-line `(-∞, 0)`. -/
def regOpenIio0 : RegOpen where
  carrier := Set.Iio 0
  isOpen' := isOpen_Iio
  reg' := by rw [closure_Iio, interior_Iic]

/-- The regular open half-line `(0, ∞)`. -/
def regOpenIoi0 : RegOpen where
  carrier := Set.Ioi 0
  isOpen' := isOpen_Ioi
  reg' := by rw [closure_Ioi, interior_Ici]

lemma regOpenIio0_inf_Ioi0 : regOpenIio0.inf regOpenIoi0 = RegOpen.bot := by
  apply RegOpen.ext
  ext x
  simp only [RegOpen.inf, regOpenIio0, regOpenIoi0, RegOpen.bot, Set.mem_inter_iff,
    Set.mem_Iio, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2
  linarith

/-- A finite `RegOpen`-partition: pairwise disjoint regular open sets with dense union. -/
def IsRegPartition {m : ℕ} (P : Fin m → RegOpen) : Prop :=
  Pairwise (fun i j => (P i).inf (P j) = RegOpen.bot) ∧
    Dense (⋃ i : Fin m, (P i).carrier)

lemma isRegPartition_top : IsRegPartition (fun _ : Fin 1 => RegOpen.top) := by
  refine ⟨fun i j hij => (hij (Subsingleton.elim i j)).elim, ?_⟩
  rw [dense_iff_closure_eq]
  have hu : (⋃ _ : Fin 1, RegOpen.top.carrier) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨0, trivial⟩
  rw [hu, closure_univ]

lemma isRegPartition_pair (U : RegOpen) : IsRegPartition ![U, U.compl] := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact U.inf_compl
    · rw [RegOpen.inf_comm]
      exact U.inf_compl
    · exact (hij rfl).elim
  · intro x
    rw [mem_closure_iff]
    intro O hO hxO
    by_cases hx : x ∈ closure U.carrier
    · obtain ⟨y, hyO, hyU⟩ := mem_closure_iff.mp hx O hO hxO
      exact ⟨y, hyO, Set.mem_iUnion.mpr ⟨0, hyU⟩⟩
    · have hxC : x ∈ U.compl.carrier := by
        change x ∈ interior U.carrierᶜ
        rwa [interior_compl, Set.mem_compl_iff]
      exact ⟨x, hxO, Set.mem_iUnion.mpr ⟨1, hxC⟩⟩

lemma isRegPartition_prod {m n : ℕ} {P : Fin m → RegOpen} {Q : Fin n → RegOpen}
    (hP : IsRegPartition P) (hQ : IsRegPartition Q) :
    IsRegPartition (fun k : Fin (m * n) =>
      (P (finProdFinEquiv.symm k).1).inf (Q (finProdFinEquiv.symm k).2)) := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    have hne : finProdFinEquiv.symm a ≠ finProdFinEquiv.symm b := fun h =>
      hab (finProdFinEquiv.symm.injective h)
    by_cases h1 : (finProdFinEquiv.symm a).1 ≠ (finProdFinEquiv.symm b).1
    · apply le_antisymm _ (RegOpen.bot_le _)
      calc _ ≤ (P (finProdFinEquiv.symm a).1).inf (P (finProdFinEquiv.symm b).1) :=
            RegOpen.le_inf
              (le_trans (RegOpen.inf_le_left _ _) (RegOpen.inf_le_left _ _))
              (le_trans (RegOpen.inf_le_right _ _) (RegOpen.inf_le_left _ _))
        _ = RegOpen.bot := hP.1 h1
    · push Not at h1
      have h2 : (finProdFinEquiv.symm a).2 ≠ (finProdFinEquiv.symm b).2 := fun h2 =>
        hne (Prod.ext h1 h2)
      apply le_antisymm _ (RegOpen.bot_le _)
      calc _ ≤ (Q (finProdFinEquiv.symm a).2).inf (Q (finProdFinEquiv.symm b).2) :=
            RegOpen.le_inf
              (le_trans (RegOpen.inf_le_left _ _) (RegOpen.inf_le_right _ _))
              (le_trans (RegOpen.inf_le_right _ _) (RegOpen.inf_le_right _ _))
        _ = RegOpen.bot := hQ.1 h2
  · intro x
    rw [mem_closure_iff]
    intro O hO hxO
    obtain ⟨y, hyO, hyP⟩ := mem_closure_iff.mp (hP.2 x) O hO hxO
    obtain ⟨i, hyPi⟩ := Set.mem_iUnion.mp hyP
    obtain ⟨z, hzOP, hzQ⟩ :=
      mem_closure_iff.mp (hQ.2 y) (O ∩ (P i).carrier) (hO.inter (P i).isOpen') ⟨hyO, hyPi⟩
    obtain ⟨j, hzQj⟩ := Set.mem_iUnion.mp hzQ
    refine ⟨z, hzOP.1, Set.mem_iUnion.mpr ⟨finProdFinEquiv (i, j), ?_⟩⟩
    simp only [Equiv.symm_apply_apply]
    exact ⟨hzOP.2, hzQj⟩

/-! ### Section 2: Boolean ultrafilters on `RegOpen` and the interleaved dense sequence -/

/-- A proper filter on the Boolean algebra `RegOpen`. -/
def IsRegFilter (F : Set RegOpen) : Prop :=
  RegOpen.top ∈ F ∧
    RegOpen.bot ∉ F ∧
    (∀ ⦃U V : RegOpen⦄, U ≤ V → U ∈ F → V ∈ F) ∧
    (∀ ⦃U V : RegOpen⦄, U ∈ F → V ∈ F → U.inf V ∈ F)

/-- A Boolean ultrafilter (maximal proper filter) on `RegOpen`. -/
def IsRegUltrafilter (F : Set RegOpen) : Prop :=
  IsRegFilter F ∧ ∀ G : Set RegOpen, IsRegFilter G → F ⊆ G → G = F

lemma exists_regUltrafilter (F₀ : Set RegOpen) (hF₀ : IsRegFilter F₀) :
    ∃ F : Set RegOpen, F₀ ⊆ F ∧ IsRegUltrafilter F := by
  let S : Set (Set RegOpen) := {G | F₀ ⊆ G ∧ IsRegFilter G}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ S, ∀ G ∈ c, G ⊆ ub := by
    intro c hc hch ⟨G₀, hG₀⟩
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_, ?_, ?_⟩, fun G hG => Set.subset_sUnion_of_mem hG⟩
    · exact Set.Subset.trans (hc hG₀).1 (Set.subset_sUnion_of_mem hG₀)
    · exact Set.mem_sUnion.mpr ⟨G₀, hG₀, (hc hG₀).2.1⟩
    · rintro ⟨G, hG, hbot⟩
      exact (hc hG).2.2.1 hbot
    · rintro U V hUV ⟨G, hG, hU⟩
      exact ⟨G, hG, (hc hG).2.2.2.1 hUV hU⟩
    · rintro U V ⟨G₁, hG₁, hU⟩ ⟨G₂, hG₂, hV⟩
      obtain ⟨G, hG, h1G, h2G⟩ := hch.directedOn G₁ hG₁ G₂ hG₂
      exact ⟨G, hG, (hc hG).2.2.2.2 (h1G hU) (h2G hV)⟩
  obtain ⟨F, hF₀F, hmax⟩ := zorn_subset_nonempty S hchain F₀ ⟨Set.Subset.rfl, hF₀⟩
  refine ⟨F, hmax.prop.1, hmax.prop.2, ?_⟩
  intro G hG hFG
  exact (hmax.eq_of_subset ⟨Set.Subset.trans hmax.prop.1 hFG, hG⟩ hFG).symm

lemma IsRegUltrafilter.mem_or_compl {F : Set RegOpen} (hF : IsRegUltrafilter F) (U : RegOpen) :
    U ∈ F ∨ U.compl ∈ F := by
  by_cases hUc : U.compl ∈ F
  · exact Or.inr hUc
  · left
    let G : Set RegOpen := {W | ∃ V ∈ F, V.inf U ≤ W}
    have hG : IsRegFilter G := by
      refine ⟨⟨RegOpen.top, hF.1.1, RegOpen.le_top _⟩, ?_, ?_, ?_⟩
      · rintro ⟨V, hV, hle⟩
        have hbot : V.inf U = RegOpen.bot := le_antisymm hle (RegOpen.bot_le _)
        exact hUc (hF.1.2.2.1 (RegOpen.le_compl_iff.mpr hbot) hV)
      · rintro W₁ W₂ h12 ⟨V, hV, hle⟩
        exact ⟨V, hV, le_trans hle h12⟩
      · rintro W₁ W₂ ⟨V₁, hV₁, hle₁⟩ ⟨V₂, hV₂, hle₂⟩
        refine ⟨V₁.inf V₂, hF.1.2.2.2 hV₁ hV₂, RegOpen.le_inf ?_ ?_⟩
        · refine le_trans ?_ hle₁
          exact RegOpen.le_inf
            (le_trans (RegOpen.inf_le_left _ _) (RegOpen.inf_le_left _ _))
            (RegOpen.inf_le_right _ _)
        · refine le_trans ?_ hle₂
          exact RegOpen.le_inf
            (le_trans (RegOpen.inf_le_left _ _) (RegOpen.inf_le_right _ _))
            (RegOpen.inf_le_right _ _)
    have hFG : F ⊆ G := fun V hV => ⟨V, hV, RegOpen.inf_le_left _ _⟩
    have hUG : U ∈ G := ⟨RegOpen.top, hF.1.1, RegOpen.inf_le_right _ _⟩
    rwa [hF.2 G hG hFG] at hUG

lemma IsRegUltrafilter.disjoint_not_mem {F : Set RegOpen} (hF : IsRegUltrafilter F)
    {U V : RegOpen} (hdisj : U.inf V = RegOpen.bot) (hU : U ∈ F) : V ∉ F := by
  intro hV
  have hmem := hF.1.2.2.2 hU hV
  rw [hdisj] at hmem
  exact hF.1.2.1 hmem

lemma IsRegUltrafilter.exists_mem_partition {F : Set RegOpen} (hF : IsRegUltrafilter F)
    {m : ℕ} {P : Fin m → RegOpen} (hP : IsRegPartition P) :
    ∃ i : Fin m, P i ∈ F := by
  by_contra hall
  push Not at hall
  have hmem : ∀ i : Fin m, (P i).compl ∈ F := fun i =>
    (hF.mem_or_compl (P i)).resolve_left (hall i)
  have hfin : ∀ s : Finset (Fin m),
      ∃ W ∈ F, ∀ i ∈ s, W ≤ (P i).compl := by
    intro s
    refine Finset.induction_on s ⟨RegOpen.top, hF.1.1, by simp⟩ ?_
    intro a s _ ⟨W, hW, hWs⟩
    refine ⟨W.inf (P a).compl, hF.1.2.2.2 hW (hmem a), ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact RegOpen.inf_le_right _ _
    · exact le_trans (RegOpen.inf_le_left _ _) (hWs i his)
  obtain ⟨W, hW, hWall⟩ := hfin Finset.univ
  have hWne : W.carrier.Nonempty := RegOpen.ne_bot_iff.mp fun hb => hF.1.2.1 (hb ▸ hW)
  obtain ⟨x, hxW⟩ := hWne
  obtain ⟨y, hyW, hyU⟩ := mem_closure_iff.mp (hP.2 x) W.carrier W.isOpen' hxW
  obtain ⟨i, hyPi⟩ := Set.mem_iUnion.mp hyU
  exact (interior_subset (hWall i (Finset.mem_univ i) hyW)) hyPi

/-- Enumeration `ℕ ≃ ℚ` used for even coordinates. -/
noncomputable def ratEnum : ℕ ≃ ℚ :=
  Classical.choice (nonempty_equiv_of_countable (α := ℕ) (β := ℚ))

/-- Subtype of rationals `q` with `q + √2 > 0`, used for odd coordinates. -/
def PosShiftedRat : Type := {q : ℚ // 0 < (q : ℝ) + Real.sqrt 2}

instance : Countable PosShiftedRat := Subtype.countable

instance : Infinite PosShiftedRat :=
  Infinite.of_injective
    (fun n : ℕ => (⟨(n : ℚ), by positivity⟩ : PosShiftedRat))
    (fun a b h => Nat.cast_injective (congrArg Subtype.val h))

/-- Enumeration `ℕ ≃ PosShiftedRat` used for odd coordinates. -/
noncomputable def posShiftEnum : ℕ ≃ PosShiftedRat :=
  Classical.choice (nonempty_equiv_of_countable (α := ℕ) (β := PosShiftedRat))

/-- The interleaved dense sequence of pairwise distinct points in `ℝ`: even indices enumerate all
of `ℚ`, and odd indices enumerate `{q + √2 : q ∈ ℚ, q + √2 > 0} ⊆ (0, ∞)`. -/
noncomputable def ptSeq (k : ℕ) : ℝ :=
  if k % 2 = 0 then ((ratEnum (k / 2) : ℚ) : ℝ)
  else ((posShiftEnum (k / 2)).1 : ℝ) + Real.sqrt 2

lemma ptSeq_even (m : ℕ) : ptSeq (2 * m) = ((ratEnum m : ℚ) : ℝ) := by
  simp [ptSeq]

lemma ptSeq_odd (m : ℕ) :
    ptSeq (2 * m + 1) = ((posShiftEnum m).1 : ℝ) + Real.sqrt 2 := by
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [ptSeq, hmod, hdiv]

lemma ptSeq_odd_pos (m : ℕ) : 0 < ptSeq (2 * m + 1) := by
  rw [ptSeq_odd]
  exact (posShiftEnum m).2

lemma rat_ne_rat_add_sqrt2 (q₁ q₂ : ℚ) : (q₁ : ℝ) ≠ (q₂ : ℝ) + Real.sqrt 2 := by
  intro h
  have hsub : Real.sqrt 2 = ((q₁ - q₂ : ℚ) : ℝ) := by
    push_cast
    linarith
  exact irrational_sqrt_two.ne_rat (q₁ - q₂) hsub

lemma ptSeq_injective : Function.Injective ptSeq := by
  intro a b hab
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · simp only [ptSeq, ha, hb, ↓reduceIte, Rat.cast_inj] at hab
    have hd : a / 2 = b / 2 := ratEnum.injective hab
    omega
  · simp only [ptSeq, ha, hb, ↓reduceIte] at hab
    exact (rat_ne_rat_add_sqrt2 _ _ hab).elim
  · simp only [ptSeq, ha, hb, ↓reduceIte] at hab
    exact (rat_ne_rat_add_sqrt2 _ _ hab.symm).elim
  · simp only [ptSeq, ha, hb, ↓reduceIte, add_left_inj, Rat.cast_inj] at hab
    have hd : a / 2 = b / 2 := posShiftEnum.injective (Subtype.ext hab)
    omega

lemma exists_infinite_rat_in_open {V : Set ℝ} (hV : IsOpen V) (hne : V.Nonempty)
    (bad : Finset ℚ) : ∃ q : ℚ, q ∉ bad ∧ (q : ℝ) ∈ V := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV x hx
  have hsub : Set.Ioo (x - δ) (x + δ) ⊆ V := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hinf : (Set.Ioo (x - δ) (x + δ) ∩ Set.range ((↑) : ℚ → ℝ)).Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    let S : Finset ℝ := hfin.toFinset
    have hmid : ∃ a b : ℝ, x - δ ≤ a ∧ a < b ∧ b ≤ x + δ ∧
        ∀ s ∈ S, s ∉ Set.Ioo a b := by
      let S' : Finset ℝ := S.filter (fun s => x - δ < s ∧ s < x + δ)
      by_cases hS' : S'.Nonempty
      · refine ⟨x - δ, S'.min' hS', le_rfl, ?_, ?_, ?_⟩
        · exact (Finset.mem_filter.mp (Finset.min'_mem S' hS')).2.1
        · exact le_of_lt (Finset.mem_filter.mp (Finset.min'_mem S' hS')).2.2
        · intro s hs ⟨h1, h2⟩
          have hs' : s ∈ S' :=
            Finset.mem_filter.mpr ⟨hs, h1, lt_of_lt_of_le h2
              (le_of_lt (Finset.mem_filter.mp (Finset.min'_mem S' hS')).2.2)⟩
          exact not_lt_of_ge (Finset.min'_le S' s hs') h2
      · rw [Finset.not_nonempty_iff_eq_empty] at hS'
        refine ⟨x - δ, x + δ, le_rfl, by linarith, le_rfl, ?_⟩
        intro s hs ⟨h1, h2⟩
        have hs' : s ∈ S' := Finset.mem_filter.mpr ⟨hs, h1, h2⟩
        rw [hS'] at hs'
        exact Finset.notMem_empty s hs'
    obtain ⟨a, b, ha, hab, hb, hno⟩ := hmid
    obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
    have hmem : (q : ℝ) ∈ S := hfin.mem_toFinset.mpr
      ⟨⟨lt_of_le_of_lt ha hqa, lt_of_lt_of_le hqb hb⟩, ⟨q, rfl⟩⟩
    exact hno (q : ℝ) hmem ⟨hqa, hqb⟩
  have hdiff : ((Set.Ioo (x - δ) (x + δ) ∩ Set.range ((↑) : ℚ → ℝ)) \
      (bad.image ((↑) : ℚ → ℝ) : Set ℝ)).Nonempty :=
    (hinf.sdiff (Finset.finite_toSet _)).nonempty
  obtain ⟨_, ⟨⟨hy1, hy2⟩, ⟨q, rfl⟩⟩, hnotbad⟩ := hdiff
  refine ⟨q, ?_, hsub ⟨hy1, hy2⟩⟩
  intro hqb
  exact hnotbad (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hqb))

lemma exists_even_ge_mem_open {V : Set ℝ} (hV : IsOpen V) (hne : V.Nonempty) (K : ℕ) :
    ∃ m : ℕ, K ≤ 2 * m ∧ ptSeq (2 * m) ∈ V := by
  obtain ⟨q, hqbad, hqV⟩ :=
    exists_infinite_rat_in_open hV hne ((Finset.range K).image ratEnum)
  refine ⟨ratEnum.symm q, ?_, ?_⟩
  · by_contra hlt
    have hm : ratEnum.symm q ∈ Finset.range K := Finset.mem_range.mpr (by omega)
    have hmem := Finset.mem_image_of_mem ratEnum hm
    rw [Equiv.apply_symm_apply] at hmem
    exact hqbad hmem
  · rw [ptSeq_even, Equiv.apply_symm_apply]
    exact hqV

lemma exists_odd_ge_mem_open_pos {V : Set ℝ} (hV : IsOpen V) (hne : V.Nonempty)
    (hpos : V ⊆ Set.Ioi 0) (K : ℕ) :
    ∃ m : ℕ, K ≤ 2 * m + 1 ∧ ptSeq (2 * m + 1) ∈ V := by
  let V' : Set ℝ := (fun x : ℝ => x + Real.sqrt 2) ⁻¹' V
  have hV' : IsOpen V' := hV.preimage (continuous_id.add continuous_const)
  obtain ⟨x, hx⟩ := hne
  have hne' : V'.Nonempty := ⟨x - Real.sqrt 2, by simpa [V'] using hx⟩
  let bad : Finset ℚ := (Finset.range K).image (fun j => (posShiftEnum j).1)
  obtain ⟨q, hqbad, hqV'⟩ := exists_infinite_rat_in_open hV' hne' bad
  have hqV : (q : ℝ) + Real.sqrt 2 ∈ V := hqV'
  let p : PosShiftedRat := ⟨q, hpos hqV⟩
  refine ⟨posShiftEnum.symm p, ?_, ?_⟩
  · by_contra hlt
    have hm : posShiftEnum.symm p ∈ Finset.range K := Finset.mem_range.mpr (by omega)
    have hmem := Finset.mem_image_of_mem (fun j => (posShiftEnum j).1) hm
    rw [posShiftEnum.apply_symm_apply] at hmem
    exact hqbad hmem
  · rw [ptSeq_odd, Equiv.apply_symm_apply]
    exact hqV

lemma nhdRegFilter (r : ℝ) : IsRegFilter {U : RegOpen | r ∈ U.carrier} :=
  ⟨trivial, id, fun _ _ hUV hr => hUV hr, fun _ _ hU hV => ⟨hU, hV⟩⟩

/-- For each `k : ℕ`, a Boolean ultrafilter on `RegOpen` containing every regular open
neighborhood of `ptSeq k`. -/
noncomputable def uf (k : ℕ) : Set RegOpen :=
  (exists_regUltrafilter {U : RegOpen | ptSeq k ∈ U.carrier} (nhdRegFilter (ptSeq k))).choose

lemma uf_isUltrafilter (k : ℕ) : IsRegUltrafilter (uf k) :=
  (exists_regUltrafilter {U : RegOpen | ptSeq k ∈ U.carrier}
    (nhdRegFilter (ptSeq k))).choose_spec.2

lemma mem_uf_of_ptSeq_mem {k : ℕ} {U : RegOpen} (h : ptSeq k ∈ U.carrier) : U ∈ uf k :=
  (exists_regUltrafilter {U : RegOpen | ptSeq k ∈ U.carrier}
    (nhdRegFilter (ptSeq k))).choose_spec.1 h

lemma exists_uf_mem_of_ne_bot {U : RegOpen} (hU : U ≠ RegOpen.bot) :
    ∃ k : ℕ, U ∈ uf k := by
  obtain ⟨m, _, hm⟩ := exists_even_ge_mem_open U.isOpen' (RegOpen.ne_bot_iff.mp hU) 0
  exact ⟨2 * m, mem_uf_of_ptSeq_mem hm⟩

/-! ### Section 3: Bounded diagonal operators on `H = ℓ²(ℕ, ℂ)` -/

/-- The separable complex Hilbert space `ℓ²(ℕ, ℂ)`. -/
abbrev H : Type := lp (fun _ : ℕ => ℂ) 2

instance : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩

/-- Boundedness of a complex sequence `ℕ → ℂ`. -/
def IsBddSeq (g : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖g k‖ ≤ C

lemma memℓp_mul_of_bdd {g : ℕ → ℂ} {C : ℝ} (hg : ∀ k, ‖g k‖ ≤ C) (v : H) :
    Memℓp (fun k => g k * v k) 2 := by
  have hv := lp.memℓp v
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hv ⊢
  simp only [ENNReal.toReal_ofNat] at hv ⊢
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hv.mul_left (C ^ 2))
  calc ‖g k * v k‖ ^ (2 : ℝ) = (‖g k‖ * ‖v k‖) ^ 2 := by
        rw [norm_mul, Real.rpow_ofNat]
    _ = ‖g k‖ ^ 2 * ‖v k‖ ^ 2 := by ring
    _ ≤ C ^ 2 * ‖v k‖ ^ (2 : ℝ) := by
        rw [Real.rpow_ofNat]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hg k) 2) (sq_nonneg _)

/-- The bounded diagonal operator `v ↦ (k ↦ g k * v k)` on `ℓ²(ℕ, ℂ)`. -/
noncomputable def diagOp (g : ℕ → ℂ) (hg : IsBddSeq g) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun k => g k * v k,
        memℓp_mul_of_bdd hg.choose_spec.2 v⟩
      map_add' := fun u v => lp.ext (funext fun k => mul_add (g k) (u k) (v k))
      map_smul' := fun c v => lp.ext (funext fun k => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring) }
    hg.choose
    (fun v => by
      have hC := hg.choose_spec.1
      have hgk := hg.choose_spec.2
      rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal),
        lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
      simp only [ENNReal.toReal_ofNat, one_div]
      have hv : Summable (fun k : ℕ => ‖v k‖ ^ (2 : ℝ)) :=
        (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp (lp.memℓp v)
      have hgv : Summable (fun k : ℕ => ‖g k * v k‖ ^ (2 : ℝ)) :=
        (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp
          (memℓp_mul_of_bdd hgk v)
      have hle : (∑' k : ℕ, ‖g k * v k‖ ^ (2 : ℝ)) ≤
          hg.choose ^ 2 * ∑' k : ℕ, ‖v k‖ ^ (2 : ℝ) := by
        rw [← Summable.tsum_mul_left]
        · refine hgv.tsum_le_tsum (fun k => ?_) (hv.mul_left _)
          rw [Real.rpow_ofNat, Real.rpow_ofNat, norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hgk k) 2) (sq_nonneg _)
        · exact hv
      have h0 : 0 ≤ ∑' k : ℕ, ‖g k * v k‖ ^ (2 : ℝ) :=
        tsum_nonneg fun k => Real.rpow_nonneg (norm_nonneg _) _
      have hv0 : 0 ≤ ∑' k : ℕ, ‖v k‖ ^ (2 : ℝ) :=
        tsum_nonneg fun k => Real.rpow_nonneg (norm_nonneg _) _
      calc (∑' k : ℕ, ‖g k * v k‖ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹)
          ≤ (hg.choose ^ 2 * ∑' k : ℕ, ‖v k‖ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) :=
            Real.rpow_le_rpow h0 hle (by positivity)
        _ = (hg.choose ^ 2) ^ ((2 : ℝ)⁻¹) *
              (∑' k : ℕ, ‖v k‖ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) :=
            Real.mul_rpow (sq_nonneg _) hv0
        _ = hg.choose * (∑' k : ℕ, ‖v k‖ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) := by
            rw [← Real.rpow_natCast hg.choose 2, ← Real.rpow_mul hC]
            norm_num)

lemma diagOp_apply (g : ℕ → ℂ) (hg : IsBddSeq g) (v : H) (k : ℕ) :
    (diagOp g hg v) k = g k * v k := rfl

lemma diagOp_ext {g₁ g₂ : ℕ → ℂ} {h₁ : IsBddSeq g₁} {h₂ : IsBddSeq g₂}
    (h : ∀ k, g₁ k = g₂ k) : diagOp g₁ h₁ = diagOp g₂ h₂ := by
  ext v : 1
  exact lp.ext (funext fun k => by simp [diagOp_apply, h k])

/-- Standard basis vector `e_k` in `ℓ²(ℕ, ℂ)`. -/
noncomputable def basisVec (k : ℕ) : H :=
  lp.single 2 k (1 : ℂ)

lemma norm_basisVec (k : ℕ) : ‖basisVec k‖ = 1 := by
  simp [basisVec, lp.norm_single]

lemma diagOp_basisVec (g : ℕ → ℂ) (hg : IsBddSeq g) (k : ℕ) :
    diagOp g hg (basisVec k) = g k • basisVec k := by
  apply lp.ext
  funext j
  simp only [diagOp_apply, basisVec, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [Pi.single_eq_of_ne hjk]

/-- Diagonal coordinate extraction `k ↦ (T e_k)_k` for any `T : H →L[ℂ] H`. -/
noncomputable def diagCoord (T : H →L[ℂ] H) (k : ℕ) : ℂ :=
  (T (basisVec k)) k

lemma diagCoord_diagOp (g : ℕ → ℂ) (hg : IsBddSeq g) (k : ℕ) :
    diagCoord (diagOp g hg) k = g k := by
  simp [diagCoord, diagOp_apply, basisVec]

lemma norm_diagCoord_le (T : H →L[ℂ] H) (k : ℕ) : ‖diagCoord T k‖ ≤ ‖T‖ := by
  calc ‖(T (basisVec k)) k‖ ≤ ‖T (basisVec k)‖ := lp.norm_apply_le_norm (by norm_num) _ k
    _ ≤ ‖T‖ * ‖basisVec k‖ := T.le_opNorm _
    _ = ‖T‖ := by rw [norm_basisVec, mul_one]

lemma diagCoord_isBdd (T : H →L[ℂ] H) : IsBddSeq (diagCoord T) :=
  ⟨‖T‖, norm_nonneg T, norm_diagCoord_le T⟩

lemma norm_diagOp_le {g : ℕ → ℂ} (hg : IsBddSeq g) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, ‖g k‖ ≤ C) : ‖diagOp g hg‖ ≤ C := by
  have hg' : IsBddSeq g := ⟨C, hC, h⟩
  have heq : diagOp g hg = diagOp g hg' := diagOp_ext (fun _ => rfl)
  rw [heq]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal),
    lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simp only [diagOp_apply, ENNReal.toReal_ofNat, one_div]
  have hv : Summable (fun k : ℕ => ‖v k‖ ^ (2 : ℝ)) :=
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp (lp.memℓp v)
  have hgv : Summable (fun k : ℕ => ‖g k * v k‖ ^ (2 : ℝ)) :=
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp (memℓp_mul_of_bdd h v)
  have hle : (∑' k : ℕ, ‖g k * v k‖ ^ (2 : ℝ)) ≤ C ^ 2 * ∑' k : ℕ, ‖v k‖ ^ (2 : ℝ) := by
    rw [← hv.tsum_mul_left]
    refine hgv.tsum_le_tsum (fun k => ?_) (hv.mul_left _)
    rw [Real.rpow_ofNat, Real.rpow_ofNat, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h k) 2) (sq_nonneg _)
  have h0 : 0 ≤ ∑' k : ℕ, ‖g k * v k‖ ^ (2 : ℝ) :=
    tsum_nonneg fun k => Real.rpow_nonneg (norm_nonneg _) _
  have hv0 : 0 ≤ ∑' k : ℕ, ‖v k‖ ^ (2 : ℝ) :=
    tsum_nonneg fun k => Real.rpow_nonneg (norm_nonneg _) _
  calc (∑' k : ℕ, ‖g k * v k‖ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹)
      ≤ (C ^ 2 * ∑' k : ℕ, ‖v k‖ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) :=
        Real.rpow_le_rpow h0 hle (by positivity)
    _ = (C ^ 2) ^ ((2 : ℝ)⁻¹) * (∑' k : ℕ, ‖v k‖ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) :=
        Real.mul_rpow (sq_nonneg _) hv0
    _ = C * (∑' k : ℕ, ‖v k‖ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast C 2, ← Real.rpow_mul hC]
        norm_num

lemma norm_apply_le_diagOp (g : ℕ → ℂ) (hg : IsBddSeq g) (k : ℕ) :
    ‖g k‖ ≤ ‖diagOp g hg‖ := by
  simpa [diagCoord_diagOp] using norm_diagCoord_le (diagOp g hg) k

lemma isBddSeq_zero : IsBddSeq (fun _ => 0) := ⟨0, le_rfl, fun _ => by simp⟩

lemma isBddSeq_one : IsBddSeq (fun _ => 1) := ⟨1, zero_le_one, fun _ => by simp⟩

lemma IsBddSeq.add {f g : ℕ → ℂ} (hf : IsBddSeq f) (hg : IsBddSeq g) :
    IsBddSeq (fun k => f k + g k) := by
  obtain ⟨C₁, hC₁, hf₁⟩ := hf
  obtain ⟨C₂, hC₂, hg₂⟩ := hg
  exact ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun k =>
    le_trans (norm_add_le _ _) (add_le_add (hf₁ k) (hg₂ k))⟩

lemma IsBddSeq.sub {f g : ℕ → ℂ} (hf : IsBddSeq f) (hg : IsBddSeq g) :
    IsBddSeq (fun k => f k - g k) := by
  obtain ⟨C₁, hC₁, hf₁⟩ := hf
  obtain ⟨C₂, hC₂, hg₂⟩ := hg
  exact ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun k =>
    le_trans (norm_sub_le _ _) (add_le_add (hf₁ k) (hg₂ k))⟩

lemma IsBddSeq.smul (c : ℂ) {f : ℕ → ℂ} (hf : IsBddSeq f) :
    IsBddSeq (fun k => c * f k) := by
  obtain ⟨C, hC, hf₁⟩ := hf
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg _) hC, fun k => ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hf₁ k) (norm_nonneg _)

lemma IsBddSeq.mul {f g : ℕ → ℂ} (hf : IsBddSeq f) (hg : IsBddSeq g) :
    IsBddSeq (fun k => f k * g k) := by
  obtain ⟨C₁, hC₁, hf₁⟩ := hf
  obtain ⟨C₂, hC₂, hg₂⟩ := hg
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun k => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hf₁ k) (hg₂ k) (norm_nonneg _) hC₁

lemma IsBddSeq.starSeq {f : ℕ → ℂ} (hf : IsBddSeq f) :
    IsBddSeq (fun k => star (f k)) := by
  obtain ⟨C, hC, hf₁⟩ := hf
  exact ⟨C, hC, fun k => by simpa using hf₁ k⟩

lemma diagOp_zero : diagOp (fun _ => 0) isBddSeq_zero = 0 := by
  ext v : 1; exact lp.ext (funext fun k => by simp [diagOp_apply])

lemma diagOp_one : diagOp (fun _ => 1) isBddSeq_one = 1 := by
  ext v : 1; exact lp.ext (funext fun k => by simp [diagOp_apply])

lemma diagOp_add {f g : ℕ → ℂ} (hf : IsBddSeq f) (hg : IsBddSeq g) :
    diagOp f hf + diagOp g hg = diagOp (fun k => f k + g k) (hf.add hg) := by
  ext v : 1; exact lp.ext (funext fun k => by simp [diagOp_apply, add_mul])

lemma diagOp_sub {f g : ℕ → ℂ} (hf : IsBddSeq f) (hg : IsBddSeq g) :
    diagOp f hf - diagOp g hg = diagOp (fun k => f k - g k) (hf.sub hg) := by
  ext v : 1; exact lp.ext (funext fun k => by simp [diagOp_apply, sub_mul])

lemma diagOp_smul (c : ℂ) {f : ℕ → ℂ} (hf : IsBddSeq f) :
    c • diagOp f hf = diagOp (fun k => c * f k) (hf.smul c) := by
  ext v : 1; exact lp.ext (funext fun k => by simp [diagOp_apply, mul_assoc])

lemma diagOp_mul {f g : ℕ → ℂ} (hf : IsBddSeq f) (hg : IsBddSeq g) :
    diagOp f hf * diagOp g hg = diagOp (fun k => f k * g k) (hf.mul hg) := by
  ext v : 1; exact lp.ext (funext fun k => by simp [diagOp_apply, mul_assoc])

lemma diagOp_star {f : ℕ → ℂ} (hf : IsBddSeq f) :
    star (diagOp f hf) = diagOp (fun k => star (f k)) hf.starSeq := by
  symm
  change diagOp (fun k => star (f k)) hf.starSeq = ContinuousLinearMap.adjoint (diagOp f hf)
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  simp only [diagOp_apply, RCLike.inner_apply, Complex.star_def, map_mul, starRingEnd_self_apply]
  ring

lemma diagOp_commute {f g : ℕ → ℂ} (hf : IsBddSeq f) (hg : IsBddSeq g) :
    Commute (diagOp f hf) (diagOp g hg) := by
  change diagOp f hf * diagOp g hg = diagOp g hg * diagOp f hf
  rw [diagOp_mul, diagOp_mul]
  exact diagOp_ext fun k => mul_comm (f k) (g k)

/-- The set of all bounded diagonal operators on `ℓ²(ℕ, ℂ)`. -/
def IsDiagOp (T : H →L[ℂ] H) : Prop :=
  ∃ (g : ℕ → ℂ) (hg : IsBddSeq g), T = diagOp g hg

lemma IsDiagOp.eq_diagOp {T : H →L[ℂ] H} (hT : IsDiagOp T) :
    T = diagOp (diagCoord T) (diagCoord_isBdd T) := by
  obtain ⟨g, hg, rfl⟩ := hT
  exact diagOp_ext fun k => (diagCoord_diagOp g hg k).symm

lemma tendsto_lp_eval {seq : ℕ → H} {w : H} (h : Tendsto seq atTop (nhds w)) (k : ℕ) :
    Tendsto (fun n => (seq n) k) atTop (nhds (w k)) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have h1 : ‖(seq n - w) k‖ ≤ ‖seq n - w‖ := lp.norm_apply_le_norm (by norm_num) (seq n - w) k
  have h2 := hN n hn
  rw [dist_eq_norm] at h2
  exact lt_of_le_of_lt (by simpa using h1) h2

lemma isClosed_isDiagOp : IsClosed {T : H →L[ℂ] H | IsDiagOp T} := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq T hseq hlim
  refine ⟨diagCoord T, diagCoord_isBdd T, ?_⟩
  ext v : 1
  apply lp.ext
  funext k
  have h1 : Tendsto (fun n => (seq n v) k) atTop (nhds ((T v) k)) :=
    tendsto_lp_eval (((ContinuousLinearMap.apply ℂ H v).continuous.tendsto T).comp hlim) k
  have h2 : Tendsto (fun n => diagCoord (seq n) k * v k) atTop
      (nhds (diagCoord T k * v k)) :=
    Filter.Tendsto.mul_const (v k) (tendsto_lp_eval
      (((ContinuousLinearMap.apply ℂ H (basisVec k)).continuous.tendsto T).comp hlim) k)
  have heq : (fun n => (seq n v) k) = (fun n => diagCoord (seq n) k * v k) := by
    funext n
    conv_lhs => rw [(hseq n).eq_diagOp, diagOp_apply]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

lemma isSelfAdjoint_diagOp_iff {g : ℕ → ℂ} (hg : IsBddSeq g) :
    IsSelfAdjoint (diagOp g hg) ↔ ∀ k, (g k).im = 0 := by
  constructor
  · intro hsa k
    have h : star (diagOp g hg) = diagOp g hg := hsa
    rw [diagOp_star] at h
    have hk := congrArg (fun T => diagCoord T k) h
    simp only [diagCoord_diagOp, Complex.star_def] at hk
    have him := congrArg Complex.im hk
    simp only [Complex.conj_im] at him
    linarith
  · intro him
    change star (diagOp g hg) = diagOp g hg
    rw [diagOp_star]
    refine diagOp_ext fun k => Complex.ext (by simp) (by simp [him k])

lemma opLE_diagOp_iff {f g : ℕ → ℂ} (hf : IsBddSeq f) (hg : IsBddSeq g)
    (hfsa : IsSelfAdjoint (diagOp f hf)) (hgsa : IsSelfAdjoint (diagOp g hg)) :
    OpLE (diagOp f hf) (diagOp g hg) ↔ ∀ k, (f k).re ≤ (g k).re := by
  have hfim := (isSelfAdjoint_diagOp_iff hf).mp hfsa
  have hgim := (isSelfAdjoint_diagOp_iff hg).mp hgsa
  constructor
  · intro ⟨_, hpos⟩ k
    have hk := hpos (basisVec k)
    rw [diagOp_sub, diagOp_basisVec, inner_smul_right, inner_self_eq_norm_sq_to_K,
      norm_basisVec] at hk
    simp only [one_pow, map_one, mul_one, Complex.sub_re] at hk
    linarith
  · intro hle
    refine ⟨hgsa.sub hfsa, fun v => ?_⟩
    rw [diagOp_sub, lp.inner_eq_tsum]
    have hsum : Summable (fun k : ℕ => @inner ℂ ℂ _ (v k) ((g k - f k) * v k)) :=
      lp.summable_inner v (diagOp (fun k => g k - f k) (hg.sub hf) v)
    change 0 ≤ (∑' k : ℕ, @inner ℂ ℂ _ (v k) ((g k - f k) * v k)).re
    rw [Complex.re_tsum hsum]
    refine tsum_nonneg fun k => ?_
    simp only [RCLike.inner_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.sub_re, Complex.sub_im, hfim k, hgim k, sub_self]
    have hd : 0 ≤ (g k).re - (f k).re := sub_nonneg.mpr (hle k)
    have hval : ((g k).re - (f k).re) * (v k).re - 0 * (v k).im =
        ((g k).re - (f k).re) * (v k).re := by ring
    have hval2 : ((g k).re - (f k).re) * (v k).im + 0 * (v k).re =
        ((g k).re - (f k).re) * (v k).im := by ring
    rw [hval, hval2]
    have hring : ((g k).re - (f k).re) * (v k).re * (v k).re -
        ((g k).re - (f k).re) * (v k).im * -(v k).im =
        ((g k).re - (f k).re) * ((v k).re ^ 2 + (v k).im ^ 2) := by ring
    rw [hring]
    positivity

lemma norm_diagOp_tail_sq {g : ℕ → ℂ} (hg : IsBddSeq g) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ k, ‖g k‖ ≤ M) (N : ℕ) (hzero : ∀ k < N, g k = 0) (v : H) :
    ‖diagOp g hg v‖ ≤
      M * (∑' k : ℕ, (if N ≤ k then ‖v k‖ ^ (2 : ℝ) else 0)) ^ ((2 : ℝ)⁻¹) := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simp only [diagOp_apply, ENNReal.toReal_ofNat, one_div]
  have hv : Summable (fun k : ℕ => ‖v k‖ ^ (2 : ℝ)) :=
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp (lp.memℓp v)
  have htail : Summable (fun k : ℕ => if N ≤ k then ‖v k‖ ^ (2 : ℝ) else 0) :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
      (fun k => by split_ifs <;> [exact le_rfl; positivity]) hv
  have hgv : Summable (fun k : ℕ => ‖g k * v k‖ ^ (2 : ℝ)) :=
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp
      (memℓp_mul_of_bdd hbound v)
  have hle : (∑' k : ℕ, ‖g k * v k‖ ^ (2 : ℝ)) ≤
      M ^ 2 * ∑' k : ℕ, (if N ≤ k then ‖v k‖ ^ (2 : ℝ) else 0) := by
    rw [← htail.tsum_mul_left]
    refine hgv.tsum_le_tsum (fun k => ?_) (htail.mul_left _)
    by_cases hk : N ≤ k
    · simp only [hk, ↓reduceIte, Real.rpow_ofNat, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hbound k) 2) (sq_nonneg _)
    · simp only [hk, ↓reduceIte, hzero k (lt_of_not_ge hk), zero_mul, norm_zero, mul_zero]
      rw [Real.zero_rpow (by norm_num)]
  have h0 : 0 ≤ ∑' k : ℕ, ‖g k * v k‖ ^ (2 : ℝ) :=
    tsum_nonneg fun k => Real.rpow_nonneg (norm_nonneg _) _
  have ht0 : 0 ≤ ∑' k : ℕ, (if N ≤ k then ‖v k‖ ^ (2 : ℝ) else 0) :=
    tsum_nonneg fun k => by split_ifs <;> positivity
  calc (∑' k : ℕ, ‖g k * v k‖ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹)
      ≤ (M ^ 2 * ∑' k : ℕ, (if N ≤ k then ‖v k‖ ^ (2 : ℝ) else 0)) ^ ((2 : ℝ)⁻¹) :=
        Real.rpow_le_rpow h0 hle (by positivity)
    _ = (M ^ 2) ^ ((2 : ℝ)⁻¹) *
          (∑' k : ℕ, (if N ≤ k then ‖v k‖ ^ (2 : ℝ) else 0)) ^ ((2 : ℝ)⁻¹) :=
        Real.mul_rpow (sq_nonneg _) ht0
    _ = M * (∑' k : ℕ, (if N ≤ k then ‖v k‖ ^ (2 : ℝ) else 0)) ^ ((2 : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hM]
        norm_num

lemma tendsto_tail_rpow_zero (v : H) :
    Tendsto (fun N : ℕ =>
      (∑' k : ℕ, (if N ≤ k then ‖v k‖ ^ (2 : ℝ) else 0)) ^ ((2 : ℝ)⁻¹))
      atTop (nhds 0) := by
  have hv : Summable (fun k : ℕ => ‖v k‖ ^ (2 : ℝ)) :=
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp (lp.memℓp v)
  have hsum : Tendsto (fun N : ℕ => ∑' k : ℕ, (if N ≤ k then ‖v k‖ ^ (2 : ℝ) else 0))
      atTop (nhds 0) := by
    have heq : (fun N : ℕ => ∑' k : ℕ, (if N ≤ k then ‖v k‖ ^ (2 : ℝ) else 0)) =
        (fun N : ℕ => (∑' k : ℕ, ‖v k‖ ^ (2 : ℝ)) -
          ∑ k ∈ Finset.range N, ‖v k‖ ^ (2 : ℝ)) := by
      funext N
      have htail : Summable (fun k : ℕ => if N ≤ k then ‖v k‖ ^ (2 : ℝ) else 0) :=
        Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
          (fun k => by split_ifs <;> [exact le_rfl; positivity]) hv
      have hfin : Summable (fun k : ℕ => if k < N then ‖v k‖ ^ (2 : ℝ) else 0) :=
        summable_of_ne_finset_zero (s := Finset.range N) fun k hk =>
          if_neg (by simpa [Finset.mem_range] using hk)
      have hadd : (∑' k : ℕ, ‖v k‖ ^ (2 : ℝ)) =
          (∑' k : ℕ, if k < N then ‖v k‖ ^ (2 : ℝ) else 0) +
          (∑' k : ℕ, if N ≤ k then ‖v k‖ ^ (2 : ℝ) else 0) := by
        rw [← hfin.tsum_add htail]
        refine tsum_congr fun k => ?_
        by_cases hk : k < N
        · simp [hk, not_le_of_gt hk]
        · simp [hk, le_of_not_gt hk]
      have hfval : (∑' k : ℕ, if k < N then ‖v k‖ ^ (2 : ℝ) else 0) =
          ∑ k ∈ Finset.range N, ‖v k‖ ^ (2 : ℝ) := by
        rw [tsum_eq_sum (s := Finset.range N) fun k hk =>
          if_neg (by simpa [Finset.mem_range] using hk)]
        exact Finset.sum_congr rfl fun k hk => if_pos (Finset.mem_range.mp hk)
      linarith
    rw [heq, ← sub_self (∑' k : ℕ, ‖v k‖ ^ (2 : ℝ))]
    exact tendsto_const_nhds.sub hv.hasSum.tendsto_sum_nat
  have hcont : ContinuousAt (fun t : ℝ => t ^ ((2 : ℝ)⁻¹)) 0 :=
    Real.continuousAt_rpow_const _ _ (Or.inr (by positivity))
  have hcomp : Tendsto ((fun t : ℝ => t ^ ((2 : ℝ)⁻¹)) ∘
      fun N : ℕ => ∑' k : ℕ, (if N ≤ k then ‖v k‖ ^ (2 : ℝ) else 0)) atTop (nhds 0) := by
    simpa using hcont.tendsto.comp hsum
  exact hcomp

/-! ### Section 4: The commutative monotone complete `AW*`-algebra `algA` -/

/-- Indicator sequence of a regular open set `U` along the ultrafilters `uf k`. -/
noncomputable def projSeq (U : RegOpen) (k : ℕ) : ℂ :=
  letI := Classical.dec
  if U ∈ uf k then 1 else 0

lemma projSeq_isBdd (U : RegOpen) : IsBddSeq (projSeq U) := by
  refine ⟨1, zero_le_one, fun k => ?_⟩
  classical
  simp only [projSeq]
  split_ifs <;> simp

/-- Diagonal projection on `ℓ²(ℕ, ℂ)` associated with `U : RegOpen`. -/
noncomputable def projOp (U : RegOpen) : H →L[ℂ] H :=
  diagOp (projSeq U) (projSeq_isBdd U)

lemma projOp_bot : projOp RegOpen.bot = 0 := by
  rw [← diagOp_zero]
  refine diagOp_ext fun k => ?_
  classical
  simp [projSeq, (uf_isUltrafilter k).1.2.1]

lemma projOp_top : projOp RegOpen.top = 1 := by
  rw [← diagOp_one]
  refine diagOp_ext fun k => ?_
  classical
  simp [projSeq, (uf_isUltrafilter k).1.1]

lemma projOp_mul (U V : RegOpen) : projOp U * projOp V = projOp (U.inf V) := by
  unfold projOp
  rw [diagOp_mul]
  refine diagOp_ext fun k => ?_
  classical
  have huf := (uf_isUltrafilter k).1
  have hiff : U.inf V ∈ uf k ↔ U ∈ uf k ∧ V ∈ uf k :=
    ⟨fun h => ⟨huf.2.2.1 (RegOpen.inf_le_left U V) h, huf.2.2.1 (RegOpen.inf_le_right U V) h⟩,
     fun ⟨hU, hV⟩ => huf.2.2.2 hU hV⟩
  by_cases hU : U ∈ uf k <;> by_cases hV : V ∈ uf k <;> simp [projSeq, hiff, hU, hV]

lemma projOp_star (U : RegOpen) : star (projOp U) = projOp U := by
  unfold projOp
  rw [diagOp_star]
  refine diagOp_ext fun k => ?_
  classical
  simp only [projSeq]
  split_ifs <;> simp

lemma projOp_isStarProjection (U : RegOpen) : OMA.S_mo_104373.IsStarProjection (projOp U) :=
  ⟨by rw [projOp_mul, RegOpen.inf_idem], projOp_star U⟩

lemma projOp_isSelfAdjoint (U : RegOpen) : IsSelfAdjoint (projOp U) := projOp_star U

lemma projOp_compl (U : RegOpen) : projOp U.compl = 1 - projOp U := by
  unfold projOp
  rw [← diagOp_one, diagOp_sub]
  refine diagOp_ext fun k => ?_
  classical
  have huf := uf_isUltrafilter k
  rcases huf.mem_or_compl U with hU | hUc
  · have hn : U.compl ∉ uf k := huf.disjoint_not_mem U.inf_compl hU
    simp [projSeq, hU, hn]
  · have hn : U ∉ uf k := fun hU => huf.disjoint_not_mem U.inf_compl hU hUc
    simp [projSeq, hUc, hn]

/-- A finite `RegOpen`-partition step operator `∑ i, c i • projOp (P i)`. -/
def IsStepOp (T : H →L[ℂ] H) : Prop :=
  ∃ (m : ℕ) (P : Fin m → RegOpen) (c : Fin m → ℂ),
    IsRegPartition P ∧ T = ∑ i : Fin m, c i • projOp (P i)

lemma stepSum_eq_diagOp {m : ℕ} (P : Fin m → RegOpen) (c : Fin m → ℂ) :
    ∃ (g : ℕ → ℂ) (hg : IsBddSeq g),
      (∑ i : Fin m, c i • projOp (P i)) = diagOp g hg ∧
      ∀ k, g k = ∑ i : Fin m, c i * projSeq (P i) k := by
  classical
  let g : ℕ → ℂ := fun k => ∑ i : Fin m, c i * projSeq (P i) k
  have hg : IsBddSeq g := by
    refine ⟨∑ i : Fin m, ‖c i‖, Finset.sum_nonneg fun i _ => norm_nonneg _, fun k => ?_⟩
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    have hp : ‖projSeq (P i) k‖ ≤ 1 := by simp only [projSeq]; split_ifs <;> simp
    exact le_trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _)) (by simp)
  refine ⟨g, hg, ?_, fun _ => rfl⟩
  ext v : 1
  apply lp.ext
  funext k
  have hval : ((∑ i : Fin m, c i • projOp (P i)) v) k =
      ∑ i : Fin m, c i * (projSeq (P i) k * v k) := by
    rw [sum_apply]
    have hcoe : ∀ s : Finset (Fin m),
        (∑ i ∈ s, (c i • projOp (P i)) v) k =
        ∑ i ∈ s, c i * (projSeq (P i) k * v k) := by
      intro s
      refine Finset.induction_on s (by simp) fun a s has ih => ?_
      rw [Finset.sum_insert has, Finset.sum_insert has, lp.coeFn_add, Pi.add_apply, ih]
      simp [projOp, diagOp_apply]
    exact hcoe Finset.univ
  rw [hval, diagOp_apply]
  simp only [g, Finset.sum_mul, mul_assoc]

lemma stepSum_diagCoord {m : ℕ} {P : Fin m → RegOpen} (hP : IsRegPartition P)
    (c : Fin m → ℂ) (k : ℕ) {i : Fin m} (hi : P i ∈ uf k) :
    diagCoord (∑ j : Fin m, c j • projOp (P j)) k = c i := by
  classical
  obtain ⟨g, hg, heq, hgk⟩ := stepSum_eq_diagOp P c
  rw [heq, diagCoord_diagOp, hgk, Finset.sum_eq_single i]
  · simp [projSeq, hi]
  · intro j _ hji
    have hnj : P j ∉ uf k := (uf_isUltrafilter k).disjoint_not_mem (hP.1 hji.symm) hi
    simp [projSeq, hnj]
  · intro h; exact (h (Finset.mem_univ i)).elim

lemma projOp_mem_stepOp (U : RegOpen) : IsStepOp (projOp U) := by
  refine ⟨2, ![U, U.compl], ![1, 0], isRegPartition_pair U, ?_⟩
  simp [Fin.sum_univ_two]

lemma stepSum_isDiagOp {m : ℕ} (P : Fin m → RegOpen) (c : Fin m → ℂ) :
    IsDiagOp (∑ i : Fin m, c i • projOp (P i)) := by
  obtain ⟨g, hg, heq, _⟩ := stepSum_eq_diagOp P c
  exact ⟨g, hg, heq⟩

/-- The unital `⋆`-subalgebra of finite `RegOpen`-partition step operators. -/
noncomputable def stepAlg : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {T | IsStepOp T}
  zero_mem' := ⟨1, fun _ => RegOpen.top, fun _ => 0, isRegPartition_top, by simp⟩
  one_mem' := ⟨1, fun _ => RegOpen.top, fun _ => 1, isRegPartition_top, by simp [projOp_top]⟩
  add_mem' := by
    rintro _ _ ⟨m, P, c, hP, rfl⟩ ⟨n, Q, d, hQ, rfl⟩
    let R : Fin (m * n) → RegOpen := fun k =>
      (P (finProdFinEquiv.symm k).1).inf (Q (finProdFinEquiv.symm k).2)
    have hR : IsRegPartition R := isRegPartition_prod hP hQ
    let e : Fin (m * n) → ℂ := fun k =>
      c (finProdFinEquiv.symm k).1 + d (finProdFinEquiv.symm k).2
    refine ⟨m * n, R, e, hR, ?_⟩
    have hL : IsDiagOp (∑ i, c i • projOp (P i) + ∑ j, d j • projOp (Q j)) := by
      obtain ⟨g₁, hg₁, h₁⟩ := stepSum_isDiagOp P c
      obtain ⟨g₂, hg₂, h₂⟩ := stepSum_isDiagOp Q d
      exact ⟨_, hg₁.add hg₂, by rw [h₁, h₂, diagOp_add]⟩
    have hM : IsDiagOp (∑ k, e k • projOp (R k)) := stepSum_isDiagOp R e
    rw [hL.eq_diagOp, hM.eq_diagOp]
    refine diagOp_ext fun k => ?_
    obtain ⟨i, hi⟩ := (uf_isUltrafilter k).exists_mem_partition hP
    obtain ⟨j, hj⟩ := (uf_isUltrafilter k).exists_mem_partition hQ
    have hij : R (finProdFinEquiv (i, j)) ∈ uf k := by
      simp only [R, Equiv.symm_apply_apply]
      exact (uf_isUltrafilter k).1.2.2.2 hi hj
    rw [stepSum_diagCoord hR e k hij]
    have hadd : diagCoord (∑ i', c i' • projOp (P i') + ∑ j', d j' • projOp (Q j')) k =
        diagCoord (∑ i', c i' • projOp (P i')) k +
        diagCoord (∑ j', d j' • projOp (Q j')) k := rfl
    rw [hadd, stepSum_diagCoord hP c k hi, stepSum_diagCoord hQ d k hj]
    exact (by simp only [e, Equiv.symm_apply_apply])
  mul_mem' := by
    rintro _ _ ⟨m, P, c, hP, rfl⟩ ⟨n, Q, d, hQ, rfl⟩
    let R : Fin (m * n) → RegOpen := fun k =>
      (P (finProdFinEquiv.symm k).1).inf (Q (finProdFinEquiv.symm k).2)
    have hR : IsRegPartition R := isRegPartition_prod hP hQ
    let e : Fin (m * n) → ℂ := fun k =>
      c (finProdFinEquiv.symm k).1 * d (finProdFinEquiv.symm k).2
    refine ⟨m * n, R, e, hR, ?_⟩
    obtain ⟨g₁, hg₁, h₁⟩ := stepSum_isDiagOp P c
    obtain ⟨g₂, hg₂, h₂⟩ := stepSum_isDiagOp Q d
    have hL : IsDiagOp ((∑ i, c i • projOp (P i)) * (∑ j, d j • projOp (Q j))) :=
      ⟨_, hg₁.mul hg₂, by rw [h₁, h₂, diagOp_mul]⟩
    have hM : IsDiagOp (∑ k, e k • projOp (R k)) := stepSum_isDiagOp R e
    rw [hL.eq_diagOp, hM.eq_diagOp]
    refine diagOp_ext fun k => ?_
    obtain ⟨i, hi⟩ := (uf_isUltrafilter k).exists_mem_partition hP
    obtain ⟨j, hj⟩ := (uf_isUltrafilter k).exists_mem_partition hQ
    have hij : R (finProdFinEquiv (i, j)) ∈ uf k := by
      simp only [R, Equiv.symm_apply_apply]
      exact (uf_isUltrafilter k).1.2.2.2 hi hj
    rw [stepSum_diagCoord hR e k hij]
    have hmul : diagCoord ((∑ i', c i' • projOp (P i')) * (∑ j', d j' • projOp (Q j'))) k =
        diagCoord (∑ i', c i' • projOp (P i')) k *
        diagCoord (∑ j', d j' • projOp (Q j')) k := by
      rw [h₁, h₂, diagOp_mul, diagCoord_diagOp, diagCoord_diagOp, diagCoord_diagOp]
    rw [hmul, stepSum_diagCoord hP c k hi, stepSum_diagCoord hQ d k hj]
    exact (by simp only [e, Equiv.symm_apply_apply])
  algebraMap_mem' r :=
    ⟨1, fun _ => RegOpen.top, fun _ => r, isRegPartition_top, by
      simp [projOp_top, Algebra.algebraMap_eq_smul_one]⟩
  star_mem' := by
    rintro _ ⟨m, P, c, hP, rfl⟩
    refine ⟨m, P, fun i => star (c i), hP, ?_⟩
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [star_smul, projOp_star]

/-- The unital commutative `C*`-subalgebra `algA ⊆ B(ℓ²(ℕ, ℂ))`, defined as the norm closure of
`stepAlg`. -/
noncomputable def algA : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := closure (stepAlg : Set (H →L[ℂ] H))
  zero_mem' := subset_closure stepAlg.zero_mem
  one_mem' := subset_closure stepAlg.one_mem
  add_mem' {a b} ha hb := by
    rw [mem_closure_iff_seq_limit] at ha hb ⊢
    obtain ⟨u, hu, hua⟩ := ha
    obtain ⟨v, hv, hvb⟩ := hb
    exact ⟨fun n => u n + v n, fun n => stepAlg.add_mem (hu n) (hv n), hua.add hvb⟩
  mul_mem' {a b} ha hb := by
    rw [mem_closure_iff_seq_limit] at ha hb ⊢
    obtain ⟨u, hu, hua⟩ := ha
    obtain ⟨v, hv, hvb⟩ := hb
    exact ⟨fun n => u n * v n, fun n => stepAlg.mul_mem (hu n) (hv n), hua.mul hvb⟩
  algebraMap_mem' r := subset_closure (stepAlg.algebraMap_mem r)
  star_mem' {a} ha := by
    rw [mem_closure_iff_seq_limit] at ha ⊢
    obtain ⟨u, hu, hua⟩ := ha
    exact ⟨fun n => star (u n), fun n => stepAlg.star_mem' (hu n), hua.star⟩

lemma algA_isClosed : IsClosed (algA : Set (H →L[ℂ] H)) :=
  isClosed_closure

lemma projOp_mem_algA (U : RegOpen) : projOp U ∈ algA :=
  subset_closure (projOp_mem_stepOp U)

lemma algA_isDiagOp {a : H →L[ℂ] H} (ha : a ∈ algA) : IsDiagOp a := by
  have hsub : (stepAlg : Set (H →L[ℂ] H)) ⊆ {T | IsDiagOp T} := by
    rintro _ ⟨m, P, c, _, rfl⟩
    exact stepSum_isDiagOp P c
  exact (closure_minimal hsub isClosed_isDiagOp) ha

lemma algA_commute {a b : H →L[ℂ] H} (ha : a ∈ algA) (hb : b ∈ algA) : Commute a b := by
  rw [(algA_isDiagOp ha).eq_diagOp, (algA_isDiagOp hb).eq_diagOp]
  exact diagOp_commute _ _

lemma algA_approx_step {a : H →L[ℂ] H} (ha : a ∈ algA) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (P : Fin m → RegOpen) (c : Fin m → ℂ),
      IsRegPartition P ∧ ‖a - ∑ i : Fin m, c i • projOp (P i)‖ < ε := by
  obtain ⟨s, hs, hdist⟩ := Metric.mem_closure_iff.mp ha ε hε
  obtain ⟨m, P, c, hP, rfl⟩ := hs
  exact ⟨m, P, c, hP, by rwa [dist_eq_norm] at hdist⟩

lemma algA_approx_step_coord {a : H →L[ℂ] H} (ha : a ∈ algA) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (P : Fin m → RegOpen) (c : Fin m → ℂ),
      IsRegPartition P ∧
      ∀ (k : ℕ) (i : Fin m), P i ∈ uf k → ‖diagCoord a k - c i‖ < ε := by
  obtain ⟨m, P, c, hP, hlt⟩ := algA_approx_step ha hε
  refine ⟨m, P, c, hP, fun k i hi => ?_⟩
  have hsub : diagCoord a k - c i = diagCoord (a - ∑ j, c j • projOp (P j)) k := by
    rw [← stepSum_diagCoord hP c k hi]
    rfl
  rw [hsub]
  exact lt_of_le_of_lt (norm_diagCoord_le _ k) hlt

lemma algA_sa_im_zero {a : H →L[ℂ] H} (ha : a ∈ selfAdjointPart (algA : Set (H →L[ℂ] H)))
    (k : ℕ) : (diagCoord a k).im = 0 := by
  have hd := algA_isDiagOp ha.1
  have hsa : IsSelfAdjoint (diagOp (diagCoord a) (diagCoord_isBdd a)) := hd.eq_diagOp ▸ ha.2
  exact (isSelfAdjoint_diagOp_iff _).mp hsa k

lemma algA_opLE_iff {a b : H →L[ℂ] H}
    (ha : a ∈ selfAdjointPart (algA : Set (H →L[ℂ] H)))
    (hb : b ∈ selfAdjointPart (algA : Set (H →L[ℂ] H))) :
    OpLE a b ↔ ∀ k, (diagCoord a k).re ≤ (diagCoord b k).re := by
  have hda := (algA_isDiagOp ha.1).eq_diagOp
  have hdb := (algA_isDiagOp hb.1).eq_diagOp
  have hsaA : IsSelfAdjoint (diagOp (diagCoord a) (diagCoord_isBdd a)) := hda ▸ ha.2
  have hsaB : IsSelfAdjoint (diagOp (diagCoord b) (diagCoord_isBdd b)) := hdb ▸ hb.2
  conv_lhs => rw [hda, hdb]
  exact opLE_diagOp_iff _ _ hsaA hsaB

/-- Spectral-cut regular open set for a bounded family `F ⊆ algA_sa` at threshold `q : ℝ`. -/
noncomputable def cutSet (F : Set (H →L[ℂ] H)) (q : ℝ) : RegOpen :=
  RegOpen.sSup {U : RegOpen | ∃ a ∈ F, ∀ k : ℕ, U ∈ uf k → q ≤ (diagCoord a k).re}

lemma cutSet_antitone (F : Set (H →L[ℂ] H)) {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) :
    cutSet F q₂ ≤ cutSet F q₁ :=
  RegOpen.sSup_le fun _ ⟨a, ha, hka⟩ =>
    RegOpen.le_sSup ⟨a, ha, fun k hk => le_trans hq (hka k hk)⟩

lemma cutSet_eq_bot_of_gt {F : Set (H →L[ℂ] H)} {M q : ℝ}
    (hM : ∀ a ∈ F, ‖a‖ ≤ M) (hq : M < q) : cutSet F q = RegOpen.bot := by
  apply le_antisymm _ (RegOpen.bot_le _)
  refine RegOpen.sSup_le fun U ⟨a, ha, hka⟩ => ?_
  by_contra hne
  have hUne : U ≠ RegOpen.bot := fun hb => hne (hb ▸ Set.Subset.rfl)
  obtain ⟨k, hk⟩ := exists_uf_mem_of_ne_bot hUne
  have h1 : q ≤ (diagCoord a k).re := hka k hk
  have h2 : (diagCoord a k).re ≤ ‖a‖ :=
    le_trans (Complex.re_le_norm _) (norm_diagCoord_le a k)
  linarith [hM a ha]

lemma cutSet_eq_top_of_le {F : Set (H →L[ℂ] H)} (hne : F.Nonempty) {M q : ℝ}
    (hM : ∀ a ∈ F, ‖a‖ ≤ M) (hq : q ≤ -M) : cutSet F q = RegOpen.top := by
  obtain ⟨a, ha⟩ := hne
  apply le_antisymm (RegOpen.le_top _)
  refine RegOpen.le_sSup ⟨a, ha, fun k _ => ?_⟩
  have h1 : -‖a‖ ≤ (diagCoord a k).re := by
    have habs : |(diagCoord a k).re| ≤ ‖a‖ :=
      le_trans (Complex.abs_re_le_norm _) (norm_diagCoord_le a k)
    exact (abs_le.mp habs).1
  linarith [hM a ha]

/-- Monotone completeness of `algA`: every norm-bounded nonempty subset of `algA_sa` (in
particular every norm-bounded monotone increasing net) has a least upper bound in `algA_sa`. -/
theorem algA_isMonotoneComplete : IsMonotoneCompleteCStar algA := by
  refine ⟨algA_isClosed, ?_⟩
  intro ι _ _ hne f hfsa ⟨M₀, hM₀⟩ _
  let F : Set (H →L[ℂ] H) := Set.range f
  have hFne : F.Nonempty := Set.range_nonempty f
  let M : ℝ := max M₀ 0 + 1
  have hMpos : 0 < M := by positivity
  have hFM : ∀ a ∈ F, ‖a‖ ≤ M := by
    rintro _ ⟨i, rfl⟩
    have hi := hM₀ i
    have hle : M₀ ≤ max M₀ 0 := le_max_left _ _
    linarith
  let S : ℕ → Set ℝ := fun k => {q : ℝ | cutSet F q ∈ uf k}
  have hSne : ∀ k, (S k).Nonempty := fun k =>
    ⟨-M, by
      change cutSet F (-M) ∈ uf k
      rw [cutSet_eq_top_of_le hFne hFM le_rfl]
      exact (uf_isUltrafilter k).1.1⟩
  have hSbdd : ∀ k, BddAbove (S k) := fun k =>
    ⟨M, fun q hq => by
      by_contra hgt
      have hb := cutSet_eq_bot_of_gt hFM (lt_of_not_ge hgt)
      change cutSet F q ∈ uf k at hq
      rw [hb] at hq
      exact (uf_isUltrafilter k).1.2.1 hq⟩
  let lam : ℕ → ℝ := fun k => sSup (S k)
  have hlam_ge : ∀ k, -M ≤ lam k := fun k =>
    le_csSup (hSbdd k) (by
      change cutSet F (-M) ∈ uf k
      rw [cutSet_eq_top_of_le hFne hFM le_rfl]
      exact (uf_isUltrafilter k).1.1)
  have hlam_le : ∀ k, lam k ≤ M := fun k =>
    csSup_le (hSne k) (fun q hq => (hSbdd k).choose_spec |> fun _ => by
      by_contra hgt
      have hb := cutSet_eq_bot_of_gt hFM (lt_of_not_ge hgt)
      change cutSet F q ∈ uf k at hq
      rw [hb] at hq
      exact (uf_isUltrafilter k).1.2.1 hq)
  have hlam_bdd : IsBddSeq (fun k => (lam k : ℂ)) :=
    ⟨M, le_of_lt hMpos, fun k => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨hlam_ge k, hlam_le k⟩⟩
  let y : H →L[ℂ] H := diagOp (fun k => (lam k : ℂ)) hlam_bdd
  have hy_mem : y ∈ algA := by
    change y ∈ closure (stepAlg : Set (H →L[ℂ] H))
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / ε)
    have hNpos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      subst hN0
      have hpos : 0 < 2 * M / ε := by positivity
      linarith
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    let δ : ℝ := 2 * M / (N : ℝ)
    have hδpos : 0 < δ := by positivity
    have hδlt : δ < ε := by
      change 2 * M / (N : ℝ) < ε
      rw [div_lt_iff₀ hNR]
      have h1 : 2 * M / ε * ε < (N : ℝ) * ε := mul_lt_mul_of_pos_right hN hε
      rw [div_mul_cancel₀ _ hε.ne'] at h1
      linarith
    let yN : H →L[ℂ] H :=
      ((-M : ℝ) : ℂ) • (1 : H →L[ℂ] H) +
        ∑ j ∈ Finset.range N, (δ : ℂ) • projOp (cutSet F (-M + ((j : ℝ) + 1) * δ))
    have hyN_mem : yN ∈ algA :=
      algA.add_mem (algA.smul_mem algA.one_mem _)
        (sum_mem fun j _ => algA.smul_mem (projOp_mem_algA _) _)
    have hdist : ‖y - yN‖ ≤ δ := by
      classical
      let gN : ℕ → ℂ := fun k =>
        ((-M : ℝ) : ℂ) +
          ∑ j ∈ Finset.range N, (δ : ℂ) * projSeq (cutSet F (-M + ((j : ℝ) + 1) * δ)) k
      have hgN : IsBddSeq gN := by
        refine ⟨M + (N : ℝ) * δ, by positivity, fun k => ?_⟩
        refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
        · simp [abs_of_pos hMpos]
        · refine le_trans (norm_sum_le _ _) ?_
          calc ∑ j ∈ Finset.range N,
                ‖(δ : ℂ) * projSeq (cutSet F (-M + ((j : ℝ) + 1) * δ)) k‖
              ≤ ∑ _ ∈ Finset.range N, δ := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδpos]
                simp only [projSeq]
                split_ifs <;> simp [le_of_lt hδpos]
            _ = (N : ℝ) * δ := by simp
      have hyN_eq : yN = diagOp gN hgN := by
        ext v : 1
        apply lp.ext
        funext k
        have hsum_k : ∀ s : Finset ℕ,
            (∑ j ∈ s, ((δ : ℂ) • projOp (cutSet F (-M + ((j : ℝ) + 1) * δ))) v) k =
            ∑ j ∈ s, (δ : ℂ) * (projSeq (cutSet F (-M + ((j : ℝ) + 1) * δ)) k * v k) := by
          intro s
          refine Finset.induction_on s (by simp) fun a s has ih => ?_
          rw [Finset.sum_insert has, Finset.sum_insert has, lp.coeFn_add, Pi.add_apply, ih]
          rfl
        rw [diagOp_apply]
        simp only [yN, gN, add_apply, lp.coeFn_add, Pi.add_apply, sum_apply,
          hsum_k (Finset.range N)]
        simp only [add_mul, Finset.sum_mul, smul_apply, one_apply_eq_self, lp.coeFn_smul,
          Pi.smul_apply, smul_eq_mul, mul_assoc]
      change ‖diagOp (fun k => (lam k : ℂ)) hlam_bdd - yN‖ ≤ δ
      rw [hyN_eq, diagOp_sub]
      refine norm_diagOp_le _ (le_of_lt hδpos) fun k => ?_
      let Aset : Finset ℕ := (Finset.range N).filter
        (fun j => cutSet F (-M + ((j : ℝ) + 1) * δ) ∈ uf k)
      let r : ℕ := Aset.card
      have hgNk : gN k = ((-M + (r : ℝ) * δ : ℝ) : ℂ) := by
        simp only [gN, projSeq, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
        change ((-M : ℝ) : ℂ) + ∑ _ ∈ Aset, (δ : ℂ) = _
        simp [r, Complex.ofReal_add, Complex.ofReal_mul]
      rw [hgNk, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have hprefix : ∀ j ∈ Finset.range N, j ∈ Aset → ∀ i < j, i ∈ Aset := by
        intro j _ hj i hij
        have hj' := (Finset.mem_filter.mp hj).2
        have hle : -M + ((i : ℝ) + 1) * δ ≤ -M + ((j : ℝ) + 1) * δ := by
          have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (le_of_lt hij)
          nlinarith
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (lt_trans hij (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)),
           (uf_isUltrafilter k).1.2.2.1 (cutSet_antitone F hle) hj'⟩
      have hAeq : Aset = Finset.range r := by
        apply Finset.eq_of_subset_of_card_le _ (by simp [r])
        intro j hj
        rw [Finset.mem_range]
        by_contra hge
        have hsub : Finset.range (j + 1) ⊆ Aset := by
          intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hi) with hlt | rfl
          · exact hprefix j (Finset.mem_filter.mp hj).1 hj i hlt
          · exact hj
        have hcard : j + 1 ≤ r := by simpa using Finset.card_le_card hsub
        omega
      constructor
      · by_cases hr0 : r = 0
        · simp only [hr0, Nat.cast_zero, zero_mul, add_zero]
          linarith [hlam_ge k]
        · have hrm1 : r - 1 ∈ Aset := by rw [hAeq, Finset.mem_range]; omega
          have hmem : -M + (((r - 1 : ℕ) : ℝ) + 1) * δ ∈ S k := (Finset.mem_filter.mp hrm1).2
          have hcs : -M + (((r - 1 : ℕ) : ℝ) + 1) * δ ≤ lam k := le_csSup (hSbdd k) hmem
          have hrc : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by
            have hr1 : 1 ≤ r := by omega
            rw [Nat.cast_sub hr1]; ring
          rw [hrc] at hcs
          linarith
      · by_cases hrN : r = N
        · have hNr : (r : ℝ) * δ = 2 * M := by
            rw [hrN]; exact mul_div_cancel₀ _ hNR.ne'
          linarith [hlam_le k]
        · have hrlt : r < N := lt_of_le_of_ne
            (by simpa [r] using Finset.card_le_card (Finset.filter_subset _ (Finset.range N))) hrN
          have hrnot : r ∉ Aset := by rw [hAeq, Finset.mem_range]; exact lt_irrefl r
          have hnotS : cutSet F (-M + ((r : ℝ) + 1) * δ) ∉ uf k := fun hm =>
            hrnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrlt, hm⟩)
          have hle : lam k ≤ -M + ((r : ℝ) + 1) * δ := by
            refine csSup_le (hSne k) fun q hq => ?_
            by_contra hgt
            exact hnotS ((uf_isUltrafilter k).1.2.2.1
              (cutSet_antitone F (le_of_lt (lt_of_not_ge hgt))) hq)
          linarith
    obtain ⟨s, hs, hsyN⟩ := Metric.mem_closure_iff.mp hyN_mem ((ε - δ) / 2) (by linarith)
    refine ⟨s, hs, ?_⟩
    rw [dist_eq_norm] at hsyN ⊢
    calc ‖y - s‖ = ‖(y - yN) + (yN - s)‖ := by congr 1; abel
      _ ≤ ‖y - yN‖ + ‖yN - s‖ := norm_add_le _ _
      _ < ε := by linarith
  have hysa : y ∈ selfAdjointPart (algA : Set (H →L[ℂ] H)) :=
    ⟨hy_mem, (isSelfAdjoint_diagOp_iff hlam_bdd).mpr fun _ => Complex.ofReal_im _⟩
  refine ⟨y, hysa, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    rw [algA_opLE_iff (hfsa i) hysa]
    intro k
    have hyk : (diagCoord y k).re = lam k := by
      simp [y, diagCoord_diagOp]
    rw [hyk]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨m, P, c, hP, happrox⟩ :=
      algA_approx_step_coord (hfsa i).1 (half_pos hε)
    obtain ⟨j, hj⟩ := (uf_isUltrafilter k).exists_mem_partition hP
    have hjk : |(diagCoord (f i) k).re - (c j).re| < ε / 2 :=
      lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (diagCoord (f i) k - c j))
        (happrox k j hj)
    have hcut : P j ≤ cutSet F ((c j).re - ε / 2) := by
      refine RegOpen.le_sSup ⟨f i, ⟨i, rfl⟩, fun k' hk' => ?_⟩
      have hk'' : |(diagCoord (f i) k').re - (c j).re| < ε / 2 :=
        lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (diagCoord (f i) k' - c j))
          (happrox k' j hk')
      have hl := (abs_lt.mp hk'').1
      linarith
    have hmem : (c j).re - ε / 2 ∈ S k := (uf_isUltrafilter k).1.2.2.1 hcut hj
    have hcs : (c j).re - ε / 2 ≤ lam k := le_csSup (hSbdd k) hmem
    have hre := (abs_lt.mp hjk).2
    linarith
  · intro u husa hub
    rw [algA_opLE_iff hysa husa]
    intro k
    have hyk : (diagCoord y k).re = lam k := by simp [y, diagCoord_diagOp]
    rw [hyk]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨m, Q, d, hQ, happrox⟩ := algA_approx_step_coord husa.1 (by positivity : 0 < ε / 3)
    obtain ⟨j, hj⟩ := (uf_isUltrafilter k).exists_mem_partition hQ
    have hjk : |(diagCoord u k).re - (d j).re| < ε / 3 :=
      lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (diagCoord u k - d j))
        (happrox k j hj)
    let q : ℝ := (d j).re + 2 * ε / 3
    have hcut : cutSet F q ≤ (Q j).compl := by
      refine RegOpen.sSup_le fun U ⟨a, ha, hka⟩ => ?_
      rw [RegOpen.le_compl_iff]
      by_contra hne
      obtain ⟨k', hk'⟩ := exists_uf_mem_of_ne_bot hne
      have hUk' : U ∈ uf k' :=
        (uf_isUltrafilter k').1.2.2.1 (RegOpen.inf_le_left _ _) hk'
      have hQk' : Q j ∈ uf k' :=
        (uf_isUltrafilter k').1.2.2.1 (RegOpen.inf_le_right _ _) hk'
      have h1 : q ≤ (diagCoord a k').re := hka k' hUk'
      obtain ⟨i, rfl⟩ := ha
      have h2 : (diagCoord (f i) k').re ≤ (diagCoord u k').re :=
        (algA_opLE_iff (hfsa i) husa).mp (hub (f i) ⟨i, rfl⟩) k'
      have h3 : |(diagCoord u k').re - (d j).re| < ε / 3 :=
        lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (diagCoord u k' - d j))
          (happrox k' j hQk')
      have h1' : (d j).re + 2 * ε / 3 ≤ (diagCoord (f i) k').re := h1
      linarith [(abs_lt.mp h3).2]
    have hnot : cutSet F q ∉ uf k := fun hq =>
      (uf_isUltrafilter k).disjoint_not_mem (Q j).inf_compl hj
        ((uf_isUltrafilter k).1.2.2.1 hcut hq)
    have hle : lam k ≤ (d j).re + 2 * ε / 3 := by
      refine csSup_le (hSne k) fun q' hq' => ?_
      by_contra hgt
      exact hnot ((uf_isUltrafilter k).1.2.2.1
        (cutSet_antitone F (le_of_lt (lt_of_not_ge hgt))) hq')
    linarith [(abs_lt.mp hjk).1]

/-- `algA` is an `AW*`-algebra: every subset `S ⊆ algA` has right annihilator `e * algA` for a
projection `e ∈ algA`. -/
theorem algA_isAWStar : IsAWStarAlgebra algA := by
  refine ⟨algA_isClosed, ?_⟩
  intro S hSA
  let W : RegOpen := RegOpen.sSup
    {U : RegOpen | ∃ s ∈ S, ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, U ∈ uf k → δ ≤ ‖diagCoord s k‖}
  let e : H →L[ℂ] H := projOp W.compl
  have he_mem : e ∈ algA := projOp_mem_algA W.compl
  refine ⟨e, he_mem, projOp_isStarProjection W.compl, ?_⟩
  have hse : ∀ s ∈ S, s ∈ algA → s * e = 0 := by
    intro s hs hsa
    rw [(algA_isDiagOp hsa).eq_diagOp]
    change diagOp _ _ * diagOp (projSeq W.compl) (projSeq_isBdd W.compl) = 0
    rw [diagOp_mul, ← diagOp_zero]
    refine diagOp_ext fun k => ?_
    classical
    by_cases hk : W.compl ∈ uf k
    · simp only [projSeq, hk, ↓reduceIte, mul_one]
      apply norm_eq_zero.mp
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
      rw [zero_add]
      obtain ⟨m, P, c, hP, happrox⟩ :=
        algA_approx_step_coord hsa (by positivity : 0 < ε / 3)
      obtain ⟨i, hi⟩ := (uf_isUltrafilter k).exists_mem_partition hP
      have hci : ‖c i‖ < 2 * ε / 3 := by
        by_contra hge
        have hPiW : P i ≤ W := by
          refine RegOpen.le_sSup ⟨s, hs, ε / 3, by positivity, fun k' hk' => ?_⟩
          have hk'' := happrox k' i hk'
          have htri : ‖c i‖ ≤ ‖diagCoord s k'‖ + ‖diagCoord s k' - c i‖ := by
            calc ‖c i‖ = ‖diagCoord s k' - (diagCoord s k' - c i)‖ := by congr 1; abel
              _ ≤ ‖diagCoord s k'‖ + ‖diagCoord s k' - c i‖ := norm_sub_le _ _
          linarith
        exact (uf_isUltrafilter k).disjoint_not_mem W.inf_compl
          ((uf_isUltrafilter k).1.2.2.1 hPiW hi) hk
      have htri : ‖diagCoord s k‖ ≤ ‖c i‖ + ‖diagCoord s k - c i‖ := by
        calc ‖diagCoord s k‖ = ‖c i + (diagCoord s k - c i)‖ := by congr 1; abel
          _ ≤ ‖c i‖ + ‖diagCoord s k - c i‖ := norm_add_le _ _
      linarith [happrox k i hi]
    · simp [projSeq, hk]
  ext a
  constructor
  · rintro ⟨ha, hann⟩
    refine ⟨a, ha, ?_⟩
    suffices h : e * a = a from h
    rw [(algA_isDiagOp ha).eq_diagOp]
    change diagOp (projSeq W.compl) (projSeq_isBdd W.compl) * diagOp _ _ = diagOp _ _
    rw [diagOp_mul]
    refine diagOp_ext fun k => ?_
    classical
    rcases (uf_isUltrafilter k).mem_or_compl W with hWk | hWck
    · have hn : W.compl ∉ uf k := (uf_isUltrafilter k).disjoint_not_mem W.inf_compl hWk
      simp only [projSeq, hn, ↓reduceIte, zero_mul]
      symm
      apply norm_eq_zero.mp
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
      rw [zero_add]
      obtain ⟨m, Q, d, hQ, happrox⟩ :=
        algA_approx_step_coord ha (by positivity : 0 < ε / 3)
      obtain ⟨j, hj⟩ := (uf_isUltrafilter k).exists_mem_partition hQ
      have hdj : ‖d j‖ < 2 * ε / 3 := by
        by_contra hge
        have hWQ : W ≤ (Q j).compl := by
          refine RegOpen.sSup_le fun U ⟨s, hs, δ, hδ, hks⟩ => ?_
          rw [RegOpen.le_compl_iff]
          by_contra hne
          obtain ⟨k', hk'⟩ := exists_uf_mem_of_ne_bot hne
          have hUk' : U ∈ uf k' :=
            (uf_isUltrafilter k').1.2.2.1 (RegOpen.inf_le_left _ _) hk'
          have hQk' : Q j ∈ uf k' :=
            (uf_isUltrafilter k').1.2.2.1 (RegOpen.inf_le_right _ _) hk'
          have hspos : 0 < ‖diagCoord s k'‖ := lt_of_lt_of_le hδ (hks k' hUk')
          have hapos : 0 < ‖diagCoord a k'‖ := by
            have htri : ‖d j‖ ≤ ‖diagCoord a k'‖ + ‖diagCoord a k' - d j‖ := by
              calc ‖d j‖ = ‖diagCoord a k' - (diagCoord a k' - d j)‖ := by congr 1; abel
                _ ≤ ‖diagCoord a k'‖ + ‖diagCoord a k' - d j‖ := norm_sub_le _ _
            linarith [happrox k' j hQk']
          have hmul0 : diagCoord s k' * diagCoord a k' = 0 := by
            have h0 : s * a = 0 := hann s hs
            have hds := (algA_isDiagOp (hSA hs)).eq_diagOp
            have hda := (algA_isDiagOp ha).eq_diagOp
            rw [hds, hda, diagOp_mul] at h0
            have hk0 := congrArg (fun T => diagCoord T k') h0
            rw [diagCoord_diagOp] at hk0
            exact hk0.trans (by simp [diagCoord])
          exact mul_ne_zero (norm_pos_iff.mp hspos) (norm_pos_iff.mp hapos) hmul0
        exact (uf_isUltrafilter k).disjoint_not_mem (Q j).inf_compl hj
          ((uf_isUltrafilter k).1.2.2.1 hWQ hWk)
      have htri : ‖diagCoord a k‖ ≤ ‖d j‖ + ‖diagCoord a k - d j‖ := by
        calc ‖diagCoord a k‖ = ‖d j + (diagCoord a k - d j)‖ := by congr 1; abel
          _ ≤ ‖d j‖ + ‖diagCoord a k - d j‖ := norm_add_le _ _
      linarith [happrox k j hj]
    · simp [projSeq, hWck]
  · rintro ⟨b, hb, rfl⟩
    refine ⟨algA.mul_mem he_mem hb, fun s hs => ?_⟩
    rw [← mul_assoc, hse s hs (hSA hs), zero_mul]

lemma algA_isMASA : IsMASA algA algA :=
  ⟨le_rfl, algA_isClosed, fun _ ha _ hb => algA_commute ha hb,
   fun _ h1 h2 _ _ => le_antisymm h2 h1⟩

/-! ### Section 5: `sotClosure algA`, `algB = algA + c₀`, `φ`, `xNet`, and the disproof -/

lemma diagOp_mem_sotClosure_algA (g : ℕ → ℂ) (hg : IsBddSeq g) :
    diagOp g hg ∈ sotClosure (algA : Set (H →L[ℂ] H)) := by
  let τ : TopologicalSpace (H →L[ℂ] H) :=
    ⨅ v : H, TopologicalSpace.induced (fun T : H →L[ℂ] H => T v) inferInstance
  change diagOp g hg ∈ @closure _ τ (algA : Set (H →L[ℂ] H))
  rw [@mem_closure_iff_nhds _ τ]
  intro O hO
  rw [@nhds_iInf _ _ (fun v : H =>
    TopologicalSpace.induced (fun T : H →L[ℂ] H => T v) inferInstance)] at hO
  rw [Filter.mem_iInf_finite] at hO
  obtain ⟨F, hFO⟩ := hO
  have hbasis : ∀ (G : Finset H) (Q : Set (H →L[ℂ] H)),
      Q ∈ (⨅ v ∈ G,
        @nhds _ (TopologicalSpace.induced (fun T : H →L[ℂ] H => T v) inferInstance)
          (diagOp g hg)) →
      ∃ ε : ℝ, 0 < ε ∧
        {T : H →L[ℂ] H | ∀ v ∈ G, ‖T v - diagOp g hg v‖ < ε} ⊆ Q := by
    classical
    intro G
    refine Finset.induction_on G ?_ ?_
    · intro Q hQ
      simp only [Finset.notMem_empty, iInf_false, iInf_top, Filter.mem_top] at hQ
      exact ⟨1, zero_lt_one, fun _ _ => hQ.symm ▸ Set.mem_univ _⟩
    · intro w G hwG ih Q hQ
      rw [Finset.iInf_insert, Filter.mem_inf_iff] at hQ
      obtain ⟨Q₁, hQ₁, Q₂, hQ₂, hsub⟩ := hQ
      rw [nhds_induced, Filter.mem_comap] at hQ₁
      obtain ⟨U, hU, hUQ₁⟩ := hQ₁
      obtain ⟨ε₁, hε₁, hball⟩ := Metric.mem_nhds_iff.mp hU
      obtain ⟨ε₂, hε₂, hQ₂'⟩ := ih Q₂ hQ₂
      refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun T hT => hsub ▸ ⟨?_, ?_⟩⟩
      · apply hUQ₁
        apply hball
        rw [Metric.mem_ball, dist_eq_norm]
        exact lt_of_lt_of_le (hT w (Finset.mem_insert_self w G)) (min_le_left _ _)
      · exact hQ₂' fun v hv =>
          lt_of_lt_of_le (hT v (Finset.mem_insert_of_mem hv)) (min_le_right _ _)
  obtain ⟨ε, hε, hsubO⟩ := hbasis F O hFO
  let C : ℝ := hg.choose
  have hC : 0 ≤ C := hg.choose_spec.1
  have hgk : ∀ k, ‖g k‖ ≤ C := hg.choose_spec.2
  let M : ℝ := C + 1
  have hMpos : 0 < M := by positivity
  have hev : ∀ v : F, ∀ᶠ N : ℕ in atTop,
      (∑' k : ℕ, (if N ≤ k then ‖v.1 k‖ ^ (2 : ℝ) else 0)) ^ ((2 : ℝ)⁻¹) < ε / (2 * M) :=
    fun v => (tendsto_tail_rpow_zero v.1).eventually (gt_mem_nhds (by positivity))
  obtain ⟨N₀, hN₀⟩ := (Filter.eventually_all.mpr hev).exists
  let N : ℕ := max N₀ 1
  have hsep : ∃ δ : ℝ, 0 < δ ∧
      ∀ i ∈ Finset.range (N + 1), ∀ j ∈ Finset.range (N + 1), i ≠ j →
        2 * δ < |ptSeq i - ptSeq j| := by
    let pairs : Finset (ℕ × ℕ) :=
      ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter (fun p => p.1 ≠ p.2)
    have hpne : pairs.Nonempty :=
      ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, Nat.zero_ne_one⟩⟩
    let sepFn : ℕ × ℕ → ℝ := fun p => |ptSeq p.1 - ptSeq p.2|
    let dmin : ℝ := (pairs.image sepFn).min' (hpne.image sepFn)
    have hdmin : 0 < dmin := by
      have hm : dmin ∈ pairs.image sepFn := Finset.min'_mem _ (hpne.image sepFn)
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hm
      rw [← hpeq]
      exact abs_pos.mpr (sub_ne_zero.mpr (ptSeq_injective.ne (Finset.mem_filter.mp hp).2))
    refine ⟨dmin / 3, by positivity, fun i hi j hj hij => ?_⟩
    have hmem : (i, j) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hij⟩
    have hle : dmin ≤ sepFn (i, j) :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem sepFn hmem)
    change dmin ≤ |ptSeq i - ptSeq j| at hle
    linarith
  obtain ⟨δ, hδ, hdisj⟩ := hsep
  let W : ℕ → RegOpen := fun i => regOpenIoo (ptSeq i - δ) (ptSeq i + δ) (by linarith)
  have hWdisj : ∀ i ∈ Finset.range (N + 1), ∀ j ∈ Finset.range (N + 1), i ≠ j →
      (W i).inf (W j) = RegOpen.bot := by
    intro i hi j hj hij
    apply RegOpen.ext
    apply Set.eq_empty_of_forall_notMem
    intro x ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩
    have hsp := hdisj i hi j hj hij
    cases lt_or_gt_of_ne (sub_ne_zero.mpr (ptSeq_injective.ne hij)) with
    | inl hlt => rw [abs_of_neg hlt] at hsp; linarith
    | inr hgt => rw [abs_of_pos hgt] at hsp; linarith
  let aN : H →L[ℂ] H := ∑ i ∈ Finset.range (N + 1), g i • projOp (W i)
  have haN : aN ∈ algA :=
    sum_mem fun i _ => algA.smul_mem (projOp_mem_algA (W i)) (g i)
  refine ⟨aN, hsubO fun w hw => ?_, haN⟩
  let v : F := ⟨w, hw⟩
  have hdaN := (algA_isDiagOp haN).eq_diagOp
  have hcoord_eq : ∀ i ∈ Finset.range (N + 1), diagCoord aN i = g i := by
    intro i hi
    classical
    have hval : diagCoord aN i = ∑ j ∈ Finset.range (N + 1), g j * projSeq (W j) i := by
      have hcoe : ∀ s : Finset ℕ,
          ((∑ j ∈ s, g j • projOp (W j)) (basisVec i)) i =
          ∑ j ∈ s, g j * projSeq (W j) i := by
        intro s
        refine Finset.induction_on s (by simp) fun b s hbs ih => ?_
        rw [sum_apply] at ih ⊢
        rw [Finset.sum_insert hbs, Finset.sum_insert hbs, lp.coeFn_add, Pi.add_apply, ih]
        simp [projOp, diagOp_apply, basisVec]
      exact hcoe (Finset.range (N + 1))
    rw [hval, Finset.sum_eq_single i]
    · have hmem : W i ∈ uf i := mem_uf_of_ptSeq_mem ⟨by linarith, by linarith⟩
      simp [projSeq, hmem]
    · intro j hj hji
      have hmem : W i ∈ uf i := mem_uf_of_ptSeq_mem ⟨by linarith, by linarith⟩
      have hnot : W j ∉ uf i :=
        (uf_isUltrafilter i).disjoint_not_mem (hWdisj i hi j hj hji.symm) hmem
      simp [projSeq, hnot]
    · intro h; exact (h hi).elim
  have hcoord_bdd : ∀ k, ‖diagCoord aN k‖ ≤ C := by
    intro k
    classical
    have hval : diagCoord aN k = ∑ j ∈ Finset.range (N + 1), g j * projSeq (W j) k := by
      have hcoe : ∀ s : Finset ℕ,
          ((∑ j ∈ s, g j • projOp (W j)) (basisVec k)) k =
          ∑ j ∈ s, g j * projSeq (W j) k := by
        intro s
        refine Finset.induction_on s (by simp) fun b s hbs ih => ?_
        rw [sum_apply] at ih ⊢
        rw [Finset.sum_insert hbs, Finset.sum_insert hbs, lp.coeFn_add, Pi.add_apply, ih]
        simp [projOp, diagOp_apply, basisVec]
      exact hcoe (Finset.range (N + 1))
    rw [hval]
    by_cases hex : ∃ i ∈ Finset.range (N + 1), W i ∈ uf k
    · obtain ⟨i, hi, hik⟩ := hex
      rw [Finset.sum_eq_single i]
      · simp [projSeq, hik, hgk i]
      · intro j hj hji
        have hnot : W j ∉ uf k :=
          (uf_isUltrafilter k).disjoint_not_mem (hWdisj i hi j hj hji.symm) hik
        simp [projSeq, hnot]
      · intro h; exact (h hi).elim
    · push Not at hex
      have h0 : (∑ j ∈ Finset.range (N + 1), g j * projSeq (W j) k) = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [projSeq, hex j hj]
      rw [h0, norm_zero]
      exact hC
  change ‖(aN - diagOp g hg) v.1‖ < ε
  rw [hdaN, diagOp_sub]
  have htail := norm_diagOp_tail_sq ((diagCoord_isBdd aN).sub hg) (by positivity : 0 ≤ 2 * M)
    (fun k => by
      have h1 := norm_sub_le (diagCoord aN k) (g k)
      have h2 := hcoord_bdd k
      have h3 := hgk k
      linarith)
    (N + 1)
    (fun k hk => sub_eq_zero.mpr (hcoord_eq k (Finset.mem_range.mpr hk)))
    v.1
  have hmon : (∑' k : ℕ, (if N + 1 ≤ k then ‖v.1 k‖ ^ (2 : ℝ) else 0)) ^ ((2 : ℝ)⁻¹) ≤
      (∑' k : ℕ, (if N₀ ≤ k then ‖v.1 k‖ ^ (2 : ℝ) else 0)) ^ ((2 : ℝ)⁻¹) := by
    have hv : Summable (fun k : ℕ => ‖v.1 k‖ ^ (2 : ℝ)) :=
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp (lp.memℓp v.1)
    have hs1 : Summable (fun k : ℕ => if N + 1 ≤ k then ‖v.1 k‖ ^ (2 : ℝ) else 0) :=
      Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
        (fun k => by split_ifs <;> [exact le_rfl; positivity]) hv
    have hs2 : Summable (fun k : ℕ => if N₀ ≤ k then ‖v.1 k‖ ^ (2 : ℝ) else 0) :=
      Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
        (fun k => by split_ifs <;> [exact le_rfl; positivity]) hv
    refine Real.rpow_le_rpow (tsum_nonneg fun k => by split_ifs <;> positivity)
      (hs1.tsum_le_tsum (fun k => ?_) hs2) (by positivity)
    by_cases hk : N + 1 ≤ k
    · have hk0 : N₀ ≤ k := le_trans (le_max_left N₀ 1) (by omega)
      simp [hk, hk0]
    · simp only [hk, ↓reduceIte]; split_ifs <;> positivity
  have hlt : 2 * M *
      (∑' k : ℕ, (if N₀ ≤ k then ‖v.1 k‖ ^ (2 : ℝ) else 0)) ^ ((2 : ℝ)⁻¹) < ε := by
    have h := mul_lt_mul_of_pos_left (hN₀ v) (by positivity : 0 < 2 * M)
    rwa [mul_div_cancel₀ _ (by positivity : (2 * M) ≠ 0)] at h
  exact lt_of_le_of_lt htail (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hmon (by positivity)) hlt)

/-- A `c₀`-diagonal operator on `ℓ²(ℕ, ℂ)`. -/
def IsC0Diag (T : H →L[ℂ] H) : Prop :=
  IsDiagOp T ∧ Tendsto (diagCoord T) atTop (nhds 0)

lemma isC0Diag_of_tendsto {h : ℕ → ℂ} (hh : IsBddSeq h) (h0 : Tendsto h atTop (nhds 0)) :
    IsC0Diag (diagOp h hh) :=
  ⟨⟨h, hh, rfl⟩, (funext (diagCoord_diagOp h hh)).symm ▸ h0⟩

lemma isClosed_isC0Diag : IsClosed {T : H →L[ℂ] H | IsC0Diag T} := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq T hseq hlim
  refine ⟨(isSeqClosed_iff_isClosed.mpr isClosed_isDiagOp) (fun n => (hseq n).1) hlim, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) (half_pos hε)
  have hnn := hn n le_rfl
  rw [dist_eq_norm] at hnn
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (hseq n).2) (ε / 2) (half_pos hε)
  refine ⟨K, fun k hk => ?_⟩
  rw [dist_zero_right]
  have hkn := hK k hk
  rw [dist_zero_right] at hkn
  have hdiff : ‖diagCoord T k - diagCoord (seq n) k‖ < ε / 2 := by
    have heq : diagCoord (seq n) k - diagCoord T k = diagCoord (seq n - T) k := rfl
    rw [norm_sub_rev, heq]
    exact lt_of_le_of_lt (norm_diagCoord_le (seq n - T) k) hnn
  calc ‖diagCoord T k‖ = ‖(diagCoord T k - diagCoord (seq n) k) + diagCoord (seq n) k‖ := by
        congr 1; abel
    _ ≤ ‖diagCoord T k - diagCoord (seq n) k‖ + ‖diagCoord (seq n) k‖ := norm_add_le _ _
    _ < ε := by linarith

lemma isC0Diag_zero : IsC0Diag 0 :=
  ⟨⟨_, isBddSeq_zero, diagOp_zero.symm⟩, by
    have h0 : diagCoord 0 = fun _ => (0 : ℂ) := rfl
    rw [h0]
    exact tendsto_const_nhds⟩

lemma IsC0Diag.add {S T : H →L[ℂ] H} (hS : IsC0Diag S) (hT : IsC0Diag T) :
    IsC0Diag (S + T) := by
  refine ⟨⟨_, (diagCoord_isBdd S).add (diagCoord_isBdd T), ?_⟩, ?_⟩
  · conv_lhs => rw [hS.1.eq_diagOp, hT.1.eq_diagOp, diagOp_add]
  · have heq : diagCoord (S + T) = fun k => diagCoord S k + diagCoord T k := rfl
    rw [heq]
    simpa using hS.2.add hT.2

lemma IsC0Diag.sub {S T : H →L[ℂ] H} (hS : IsC0Diag S) (hT : IsC0Diag T) :
    IsC0Diag (S - T) := by
  refine ⟨⟨_, (diagCoord_isBdd S).sub (diagCoord_isBdd T), ?_⟩, ?_⟩
  · conv_lhs => rw [hS.1.eq_diagOp, hT.1.eq_diagOp, diagOp_sub]
  · have heq : diagCoord (S - T) = fun k => diagCoord S k - diagCoord T k := rfl
    rw [heq]
    simpa using hS.2.sub hT.2

lemma IsC0Diag.smul (c : ℂ) {T : H →L[ℂ] H} (hT : IsC0Diag T) : IsC0Diag (c • T) := by
  refine ⟨⟨_, (diagCoord_isBdd T).smul c, ?_⟩, ?_⟩
  · conv_lhs => rw [hT.1.eq_diagOp, diagOp_smul]
  · have heq : diagCoord (c • T) = fun k => c * diagCoord T k := rfl
    rw [heq]
    simpa using hT.2.const_mul c

lemma IsC0Diag.starOp {T : H →L[ℂ] H} (hT : IsC0Diag T) : IsC0Diag (star T) := by
  have hst : star T = diagOp (fun k => star (diagCoord T k)) (diagCoord_isBdd T).starSeq := by
    conv_lhs => rw [hT.1.eq_diagOp, diagOp_star]
  refine ⟨⟨_, (diagCoord_isBdd T).starSeq, hst⟩, ?_⟩
  have heq : diagCoord (star T) = fun k => star (diagCoord T k) :=
    funext fun k => by rw [hst, diagCoord_diagOp]
  rw [heq]
  simpa using hT.2.star

lemma IsC0Diag.mul_diag_left {S T : H →L[ℂ] H} (hS : IsDiagOp S) (hT : IsC0Diag T) :
    IsC0Diag (S * T) := by
  have hm : S * T = diagOp (fun k => diagCoord S k * diagCoord T k)
      ((diagCoord_isBdd S).mul (diagCoord_isBdd T)) := by
    conv_lhs => rw [hS.eq_diagOp, hT.1.eq_diagOp, diagOp_mul]
  refine ⟨⟨_, _, hm⟩, ?_⟩
  have heq : diagCoord (S * T) = fun k => diagCoord S k * diagCoord T k :=
    funext fun k => by rw [hm, diagCoord_diagOp]
  rw [heq]
  refine squeeze_zero_norm (fun k => ?_) (hT.2.norm.const_mul ‖S‖ |> fun h => by simpa using h)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_diagCoord_le S k) (norm_nonneg _)

lemma IsC0Diag.mul_diag_right {S T : H →L[ℂ] H} (hS : IsC0Diag S) (hT : IsDiagOp T) :
    IsC0Diag (S * T) := by
  have hcomm : S * T = T * S := by
    rw [hS.1.eq_diagOp, hT.eq_diagOp]
    exact diagOp_commute _ _
  rw [hcomm]
  exact hS.mul_diag_left hT

/-- Every `a ∈ algA` has norm dominated by `‖a + c‖` for any `c₀`-diagonal perturbation `c`. -/
lemma norm_le_norm_add_c0 {a c : H →L[ℂ] H} (ha : a ∈ algA) (hc : IsC0Diag c) :
    ‖a‖ ≤ ‖a + c‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  by_cases hsmall : ‖a‖ ≤ ε
  · linarith [norm_nonneg (a + c)]
  · obtain ⟨m, P, d, hP, happrox⟩ :=
      algA_approx_step ha (by positivity : 0 < ε / 3)
    have hbig : ‖a‖ - ε / 3 < ‖∑ i : Fin m, d i • projOp (P i)‖ := by
      have htri : ‖a‖ ≤ ‖a - ∑ i, d i • projOp (P i)‖ + ‖∑ i, d i • projOp (P i)‖ := by
        calc ‖a‖ = ‖(a - ∑ i, d i • projOp (P i)) + ∑ i, d i • projOp (P i)‖ := by
              congr 1; abel
          _ ≤ _ := norm_add_le _ _
      linarith
    have hex : ∃ i : Fin m, P i ≠ RegOpen.bot ∧ ‖a‖ - ε / 3 < ‖d i‖ := by
      by_contra hall
      push Not at hall
      have hsd := stepSum_isDiagOp P d
      have hle : ‖∑ i : Fin m, d i • projOp (P i)‖ ≤ ‖a‖ - ε / 3 := by
        rw [hsd.eq_diagOp]
        refine norm_diagOp_le _ (by linarith) fun k => ?_
        obtain ⟨i, hi⟩ := (uf_isUltrafilter k).exists_mem_partition hP
        rw [stepSum_diagCoord hP d k hi]
        exact hall i fun hb => (uf_isUltrafilter k).1.2.1 (hb ▸ hi)
      linarith
    obtain ⟨i, hPine, hdi⟩ := hex
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hc.2) (ε / 3) (by positivity)
    obtain ⟨n, hnK, hmem⟩ :=
      exists_even_ge_mem_open (P i).isOpen' (RegOpen.ne_bot_iff.mp hPine) K
    have hiuf : P i ∈ uf (2 * n) := mem_uf_of_ptSeq_mem hmem
    have hck : ‖diagCoord c (2 * n)‖ < ε / 3 := by
      simpa [dist_zero_right] using hK (2 * n) hnK
    have hak : ‖a‖ - 2 * ε / 3 < ‖diagCoord a (2 * n)‖ := by
      have hdiff : ‖diagCoord a (2 * n) - d i‖ < ε / 3 := by
        have heq : diagCoord a (2 * n) - d i =
            diagCoord (a - ∑ j, d j • projOp (P j)) (2 * n) := by
          rw [← stepSum_diagCoord hP d (2 * n) hiuf]; rfl
        rw [heq]
        exact lt_of_le_of_lt (norm_diagCoord_le _ _) happrox
      have htri : ‖d i‖ ≤ ‖diagCoord a (2 * n)‖ + ‖diagCoord a (2 * n) - d i‖ := by
        calc ‖d i‖ = ‖diagCoord a (2 * n) - (diagCoord a (2 * n) - d i)‖ := by congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      linarith
    have hac : ‖diagCoord (a + c) (2 * n)‖ ≤ ‖a + c‖ := norm_diagCoord_le (a + c) (2 * n)
    have htri : ‖diagCoord a (2 * n)‖ ≤
        ‖diagCoord (a + c) (2 * n)‖ + ‖diagCoord c (2 * n)‖ := by
      have heq : diagCoord a (2 * n) = diagCoord (a + c) (2 * n) - diagCoord c (2 * n) := by
        change (a (basisVec (2 * n))) (2 * n) =
          (a (basisVec (2 * n))) (2 * n) + (c (basisVec (2 * n))) (2 * n) -
          (c (basisVec (2 * n))) (2 * n)
        ring
      conv_lhs => rw [heq]
      exact norm_sub_le _ _
    linarith

lemma algA_add_c0_unique {a₁ a₂ c₁ c₂ : H →L[ℂ] H}
    (ha₁ : a₁ ∈ algA) (ha₂ : a₂ ∈ algA) (hc₁ : IsC0Diag c₁) (hc₂ : IsC0Diag c₂)
    (heq : a₁ + c₁ = a₂ + c₂) : a₁ = a₂ := by
  have hsub : (a₁ - a₂) + (c₁ - c₂) = 0 := by
    calc (a₁ - a₂) + (c₁ - c₂) = (a₁ + c₁) - (a₂ + c₂) := by abel
      _ = 0 := sub_eq_zero.mpr heq
  have h0 : ‖a₁ - a₂‖ ≤ 0 := by
    simpa [hsub] using norm_le_norm_add_c0 (algA.sub_mem ha₁ ha₂) (hc₁.sub hc₂)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- The unital `C*`-subalgebra `algB = algA + c₀(ℕ) ⊆ sotClosure algA`. -/
noncomputable def algB : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {T | ∃ a ∈ algA, ∃ c, IsC0Diag c ∧ T = a + c}
  zero_mem' := ⟨0, algA.zero_mem, 0, isC0Diag_zero, by simp⟩
  one_mem' := ⟨1, algA.one_mem, 0, isC0Diag_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, ha₁, c₁, hc₁, rfl⟩ ⟨a₂, ha₂, c₂, hc₂, rfl⟩
    exact ⟨a₁ + a₂, algA.add_mem ha₁ ha₂, c₁ + c₂, hc₁.add hc₂, by abel⟩
  mul_mem' := by
    rintro _ _ ⟨a₁, ha₁, c₁, hc₁, rfl⟩ ⟨a₂, ha₂, c₂, hc₂, rfl⟩
    refine ⟨a₁ * a₂, algA.mul_mem ha₁ ha₂, a₁ * c₂ + c₁ * a₂ + c₁ * c₂,
      ((hc₂.mul_diag_left (algA_isDiagOp ha₁)).add
        (hc₁.mul_diag_right (algA_isDiagOp ha₂))).add (hc₂.mul_diag_left hc₁.1), ?_⟩
    noncomm_ring
  algebraMap_mem' r := ⟨algebraMap ℂ _ r, algA.algebraMap_mem r, 0, isC0Diag_zero, by simp⟩
  star_mem' := by
    rintro _ ⟨a, ha, c, hc, rfl⟩
    exact ⟨star a, algA.star_mem' ha, star c, hc.starOp, star_add a c⟩

lemma algA_le_algB : algA ≤ algB := fun a ha => ⟨a, ha, 0, isC0Diag_zero, (add_zero a).symm⟩

lemma c0_mem_algB {c : H →L[ℂ] H} (hc : IsC0Diag c) : c ∈ algB :=
  ⟨0, algA.zero_mem, c, hc, (zero_add c).symm⟩

lemma algB_isClosed : IsClosed (algB : Set (H →L[ℂ] H)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq T hseq hlim
  choose a ha c hc heq using hseq
  have hCauchyT : CauchySeq seq := hlim.cauchySeq
  have hCauchyA : CauchySeq a := by
    rw [Metric.cauchySeq_iff] at hCauchyT ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hCauchyT ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hmn := hN m hm n hn
    rw [dist_eq_norm, heq m, heq n] at hmn
    have hrew : (a m + c m) - (a n + c n) = (a m - a n) + (c m - c n) := by abel
    rw [hrew] at hmn
    exact lt_of_le_of_lt (norm_le_norm_add_c0 (algA.sub_mem (ha m) (ha n)) ((hc m).sub (hc n))) hmn
  obtain ⟨aLim, haLim⟩ := cauchySeq_tendsto_of_complete hCauchyA
  have haLim_mem : aLim ∈ algA := algA_isClosed.isSeqClosed ha haLim
  have hc_lim : Tendsto c atTop (nhds (T - aLim)) := by
    have heqc : c = fun n => seq n - a n := funext fun n => by rw [heq n]; abel
    rw [heqc]
    exact hlim.sub haLim
  have hcLim : IsC0Diag (T - aLim) := isClosed_isC0Diag.isSeqClosed hc hc_lim
  exact ⟨aLim, haLim_mem, T - aLim, hcLim, by abel⟩

lemma algB_subset_sotClosure :
    (algB : Set (H →L[ℂ] H)) ⊆ sotClosure (algA : Set (H →L[ℂ] H)) := by
  rintro T ⟨a, ha, c, hc, rfl⟩
  have hd : IsDiagOp (a + c) :=
    ⟨_, (diagCoord_isBdd a).add (diagCoord_isBdd c), by
      conv_lhs => rw [(algA_isDiagOp ha).eq_diagOp, hc.1.eq_diagOp, diagOp_add]⟩
  rw [hd.eq_diagOp]
  exact diagOp_mem_sotClosure_algA _ _

/-- The `algA`-component of an element `b : algB`. -/
noncomputable def phiVal (b : algB) : H →L[ℂ] H :=
  b.2.choose

lemma phiVal_spec (b : algB) :
    phiVal b ∈ algA ∧ ∃ c, IsC0Diag c ∧ (b : H →L[ℂ] H) = phiVal b + c :=
  ⟨b.2.choose_spec.1, b.2.choose_spec.2⟩

lemma phiVal_eq_of_decomp {b : algB} {a c : H →L[ℂ] H}
    (ha : a ∈ algA) (hc : IsC0Diag c) (h : (b : H →L[ℂ] H) = a + c) :
    phiVal b = a := by
  obtain ⟨hpa, cp, hcp, hbp⟩ := phiVal_spec b
  exact algA_add_c0_unique hpa ha hcp hc (hbp.symm.trans h)

/-- The idempotent `⋆`-epimorphism `φ : algB → algA` (viewed as `algB →⋆ₐ[ℂ] algB`). -/
noncomputable def phiHom : algB →⋆ₐ[ℂ] algB where
  toFun b := ⟨phiVal b, algA_le_algB (phiVal_spec b).1⟩
  map_one' := Subtype.ext (phiVal_eq_of_decomp algA.one_mem isC0Diag_zero (add_zero _).symm)
  map_mul' b₁ b₂ := by
    apply Subtype.ext
    obtain ⟨ha₁, c₁, hc₁, h₁⟩ := phiVal_spec b₁
    obtain ⟨ha₂, c₂, hc₂, h₂⟩ := phiVal_spec b₂
    refine phiVal_eq_of_decomp (b := b₁ * b₂) (algA.mul_mem ha₁ ha₂)
      (((hc₂.mul_diag_left (algA_isDiagOp ha₁)).add
        (hc₁.mul_diag_right (algA_isDiagOp ha₂))).add (hc₂.mul_diag_left hc₁.1)) ?_
    change (b₁ : H →L[ℂ] H) * (b₂ : H →L[ℂ] H) =
      phiVal b₁ * phiVal b₂ + (phiVal b₁ * c₂ + c₁ * phiVal b₂ + c₁ * c₂)
    rw [h₁, h₂]
    noncomm_ring
  map_zero' := Subtype.ext (phiVal_eq_of_decomp algA.zero_mem isC0Diag_zero (add_zero _).symm)
  map_add' b₁ b₂ := by
    apply Subtype.ext
    obtain ⟨ha₁, c₁, hc₁, h₁⟩ := phiVal_spec b₁
    obtain ⟨ha₂, c₂, hc₂, h₂⟩ := phiVal_spec b₂
    refine phiVal_eq_of_decomp (b := b₁ + b₂) (algA.add_mem ha₁ ha₂) (hc₁.add hc₂) ?_
    change (b₁ : H →L[ℂ] H) + (b₂ : H →L[ℂ] H) = (phiVal b₁ + phiVal b₂) + (c₁ + c₂)
    rw [h₁, h₂]
    abel
  commutes' r := Subtype.ext
    (phiVal_eq_of_decomp (algA.algebraMap_mem r) isC0Diag_zero (add_zero _).symm)
  map_star' b := by
    apply Subtype.ext
    obtain ⟨ha, c, hc, h⟩ := phiVal_spec b
    refine phiVal_eq_of_decomp (b := star b) (algA.star_mem' ha) hc.starOp ?_
    change star (b : H →L[ℂ] H) = star (phiVal b) + star c
    rw [h, star_add]

lemma phiHom_range :
    Set.range (fun b : algB => (phiHom b : H →L[ℂ] H)) = (algA : Set (H →L[ℂ] H)) := by
  ext a
  constructor
  · rintro ⟨b, rfl⟩
    exact (phiVal_spec b).1
  · intro ha
    refine ⟨⟨a, algA_le_algB ha⟩, ?_⟩
    exact phiVal_eq_of_decomp ha isC0Diag_zero (add_zero a).symm

lemma phiHom_idem (b : algB) : phiHom (phiHom b) = phiHom b :=
  Subtype.ext (phiVal_eq_of_decomp (phiVal_spec b).1 isC0Diag_zero (add_zero _).symm)

/-- Finite even-index indicator sequence at stage `n`. -/
def xSeq (n k : ℕ) : ℂ :=
  if k % 2 = 0 ∧ k / 2 ≤ n then 1 else 0

/-- Full even-index indicator sequence. -/
def xLimSeq (k : ℕ) : ℂ :=
  if k % 2 = 0 then 1 else 0

lemma xSeq_isBdd (n : ℕ) : IsBddSeq (xSeq n) :=
  ⟨1, zero_le_one, fun k => by simp only [xSeq]; split_ifs <;> simp⟩

lemma xLimSeq_isBdd : IsBddSeq xLimSeq :=
  ⟨1, zero_le_one, fun k => by simp only [xLimSeq]; split_ifs <;> simp⟩

/-- The monotone increasing sequence `xNet : ℕ → B(H)` in `c₀(ℕ)_sa ⊆ algB_sa`. -/
noncomputable def xNet (n : ℕ) : H →L[ℂ] H :=
  diagOp (xSeq n) (xSeq_isBdd n)

/-- The strong limit `xLim` of `xNet`. -/
noncomputable def xLim : H →L[ℂ] H :=
  diagOp xLimSeq xLimSeq_isBdd

lemma xNet_isC0 (n : ℕ) : IsC0Diag (xNet n) := by
  refine isC0Diag_of_tendsto (xSeq_isBdd n) ?_
  refine tendsto_atTop_of_eventually_const (i₀ := 2 * n + 2) fun k hk => ?_
  have hnot : ¬ (k % 2 = 0 ∧ k / 2 ≤ n) := by omega
  simp [xSeq, hnot]

lemma xNet_mem_algB (n : ℕ) : xNet n ∈ algB := c0_mem_algB (xNet_isC0 n)

lemma xNet_isSelfAdjoint (n : ℕ) : IsSelfAdjoint (xNet n) :=
  (isSelfAdjoint_diagOp_iff (xSeq_isBdd n)).mpr fun k => by
    simp only [xSeq]; split_ifs <;> simp

lemma xNet_norm_le (n : ℕ) : ‖xNet n‖ ≤ 1 :=
  norm_diagOp_le (xSeq_isBdd n) zero_le_one fun k => by
    simp only [xSeq]; split_ifs <;> simp

lemma xNet_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → OpLE (xNet i) (xNet j) := by
  intro i j hij
  exact (opLE_diagOp_iff (xSeq_isBdd i) (xSeq_isBdd j)
    (xNet_isSelfAdjoint i) (xNet_isSelfAdjoint j)).mpr fun k => by
    simp only [xSeq]
    by_cases hi : k % 2 = 0 ∧ k / 2 ≤ i
    · have hj : k % 2 = 0 ∧ k / 2 ≤ j := ⟨hi.1, le_trans hi.2 hij⟩
      simp [hi, hj]
    · simp only [hi, ↓reduceIte, Complex.zero_re]
      split_ifs <;> simp

lemma xNet_commute (i j : ℕ) : Commute (xNet i) (xNet j) :=
  diagOp_commute _ _

lemma xNet_tendstoSOT : TendstoSOT xNet xLim := by
  intro v
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_tail_rpow_zero v)) ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm, ← sub_apply]
  change ‖(diagOp (xSeq n) (xSeq_isBdd n) - diagOp xLimSeq xLimSeq_isBdd) v‖ < ε
  rw [diagOp_sub]
  have htail := norm_diagOp_tail_sq ((xSeq_isBdd n).sub xLimSeq_isBdd) zero_le_one
    (fun k => by
      simp only [xSeq, xLimSeq]
      by_cases h1 : k % 2 = 0 <;> by_cases h2 : k / 2 ≤ n <;> simp [h1, h2])
    (2 * n + 1)
    (fun k hk => by
      simp only [xSeq, xLimSeq]
      by_cases h1 : k % 2 = 0
      · have h2 : k / 2 ≤ n := by omega
        simp [h1, h2]
      · simp [h1])
    v
  rw [one_mul] at htail
  have hlt := hN (2 * n + 1) (by omega)
  rw [dist_zero_right, Real.norm_of_nonneg
    (Real.rpow_nonneg (tsum_nonneg fun k => by split_ifs <;> positivity) _)] at hlt
  exact lt_of_le_of_lt htail hlt

lemma xLim_mem_sotClosure : xLim ∈ sotClosure (algA : Set (H →L[ℂ] H)) :=
  diagOp_mem_sotClosure_algA xLimSeq xLimSeq_isBdd

lemma xLim_not_mem_algB : xLim ∉ algB := by
  rintro ⟨a, ha, c, hc, heq⟩
  obtain ⟨m, P, d, hP, happrox⟩ := algA_approx_step_coord ha (by norm_num : (0 : ℝ) < 1 / 5)
  obtain ⟨y, hypos, hyU⟩ :=
    mem_closure_iff.mp (hP.2 (1 : ℝ)) (Set.Ioi (0 : ℝ)) isOpen_Ioi (Set.mem_Ioi.mpr zero_lt_one)
  obtain ⟨i, hyPi⟩ := Set.mem_iUnion.mp hyU
  let V : Set ℝ := (P i).carrier ∩ Set.Ioi 0
  have hVopen : IsOpen V := (P i).isOpen'.inter isOpen_Ioi
  have hVne : V.Nonempty := ⟨y, hyPi, hypos⟩
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hc.2) (1 / 5) (by norm_num)
  obtain ⟨m₁, hm₁K, hm₁V⟩ := exists_even_ge_mem_open hVopen hVne K
  obtain ⟨m₂, hm₂K, hm₂V⟩ :=
    exists_odd_ge_mem_open_pos hVopen hVne Set.inter_subset_right K
  have h1_eq : (1 : ℂ) = diagCoord a (2 * m₁) + diagCoord c (2 * m₁) := by
    have hk := congrArg (fun T => diagCoord T (2 * m₁)) heq
    have hadd : diagCoord (a + c) (2 * m₁) = diagCoord a (2 * m₁) + diagCoord c (2 * m₁) := rfl
    rw [hadd] at hk
    simpa [xLim, diagCoord_diagOp, xLimSeq] using hk
  have h0_eq : (0 : ℂ) = diagCoord a (2 * m₂ + 1) + diagCoord c (2 * m₂ + 1) := by
    have hk := congrArg (fun T => diagCoord T (2 * m₂ + 1)) heq
    have hadd : diagCoord (a + c) (2 * m₂ + 1) =
        diagCoord a (2 * m₂ + 1) + diagCoord c (2 * m₂ + 1) := rfl
    rw [hadd] at hk
    have hmod : (2 * m₂ + 1) % 2 = 1 := by omega
    simpa [xLim, diagCoord_diagOp, xLimSeq, hmod] using hk
  have ha1 := happrox (2 * m₁) i (mem_uf_of_ptSeq_mem hm₁V.1)
  have ha2 := happrox (2 * m₂ + 1) i (mem_uf_of_ptSeq_mem hm₂V.1)
  have hc1 : ‖diagCoord c (2 * m₁)‖ < 1 / 5 := by
    simpa [dist_zero_right] using hK (2 * m₁) hm₁K
  have hc2 : ‖diagCoord c (2 * m₂ + 1)‖ < 1 / 5 := by
    simpa [dist_zero_right] using hK (2 * m₂ + 1) hm₂K
  have hd1 : ‖(1 : ℂ) - d i‖ < 2 / 5 := by
    calc ‖(1 : ℂ) - d i‖
        = ‖(diagCoord a (2 * m₁) - d i) + diagCoord c (2 * m₁)‖ := by
          rw [h1_eq]; congr 1; ring
      _ ≤ ‖diagCoord a (2 * m₁) - d i‖ + ‖diagCoord c (2 * m₁)‖ := norm_add_le _ _
      _ < 2 / 5 := by linarith
  have hd2 : ‖d i‖ < 2 / 5 := by
    calc ‖d i‖
        = ‖-(diagCoord a (2 * m₂ + 1) - d i) - diagCoord c (2 * m₂ + 1)‖ := by
          congr 1
          have : diagCoord a (2 * m₂ + 1) = -diagCoord c (2 * m₂ + 1) := by
            linear_combination -h0_eq
          linear_combination this
      _ ≤ ‖-(diagCoord a (2 * m₂ + 1) - d i)‖ + ‖diagCoord c (2 * m₂ + 1)‖ := norm_sub_le _ _
      _ = ‖diagCoord a (2 * m₂ + 1) - d i‖ + ‖diagCoord c (2 * m₂ + 1)‖ := by rw [norm_neg]
      _ < 2 / 5 := by linarith
  have hone : (1 : ℝ) ≤ ‖(1 : ℂ) - d i‖ + ‖d i‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖((1 : ℂ) - d i) + d i‖ := by congr 1; ring
      _ ≤ ‖(1 : ℂ) - d i‖ + ‖d i‖ := norm_add_le _ _
  linarith

lemma imageNet_eq_zero (n : ℕ) : imageNet phiHom xNet xNet_mem_algB n = 0 :=
  phiVal_eq_of_decomp algA.zero_mem (xNet_isC0 n) (zero_add _).symm

lemma zero_isLUB_imageNet :
    IsLUBIn (algA : Set (H →L[ℂ] H))
      (Set.range (imageNet phiHom xNet xNet_mem_algB)) 0 := by
  refine ⟨⟨algA.zero_mem, IsSelfAdjoint.zero _⟩, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    rw [imageNet_eq_zero]
    exact ⟨by simp [IsSelfAdjoint.zero], fun v => by simp⟩
  · intro u _ hu
    exact hu 0 ⟨0, imageNet_eq_zero 0⟩

lemma zero_mem_sotClosure : (0 : H →L[ℂ] H) ∈ sotClosure (algA : Set (H →L[ℂ] H)) :=
  algB_subset_sotClosure algB.zero_mem

lemma zero_tendstoSOT_imageNet : TendstoSOT (imageNet phiHom xNet xNet_mem_algB) 0 := by
  intro v
  have heq : (fun n => imageNet phiHom xNet xNet_mem_algB n v) = fun _ => 0 :=
    funext fun n => by simp [imageNet_eq_zero]
  rw [heq]
  simp

lemma mem_spanWith_decomp (s : spanWith algB xLim) :
    ∃ b : algB, ∃ μ : ℂ, (s : H →L[ℂ] H) = (b : H →L[ℂ] H) + μ • xLim := by
  have hs : (s : H →L[ℂ] H) ∈ Submodule.span ℂ ((algB : Set (H →L[ℂ] H)) ∪ {xLim}) := s.2
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hs
  · rintro t (ht | rfl)
    · exact ⟨⟨t, ht⟩, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  · exact ⟨0, 0, by simp⟩
  · rintro _ _ _ _ ⟨b₁, μ₁, rfl⟩ ⟨b₂, μ₂, rfl⟩
    exact ⟨b₁ + b₂, μ₁ + μ₂, by simp [add_smul]; abel⟩
  · rintro r _ _ ⟨b, μ, rfl⟩
    exact ⟨r • b, r * μ, by simp [smul_add, mul_smul]⟩

lemma spanWith_decomp_unique {b₁ b₂ : algB} {μ₁ μ₂ : ℂ}
    (h : (b₁ : H →L[ℂ] H) + μ₁ • xLim = (b₂ : H →L[ℂ] H) + μ₂ • xLim) :
    b₁ = b₂ ∧ μ₁ = μ₂ := by
  have hμ : μ₁ = μ₂ := by
    by_contra hne
    have hsub : (μ₁ - μ₂) • xLim = (b₂ : H →L[ℂ] H) - (b₁ : H →L[ℂ] H) := by
      rw [sub_smul, sub_eq_sub_iff_add_eq_add]
      calc μ₁ • xLim + (b₁ : H →L[ℂ] H) = (b₁ : H →L[ℂ] H) + μ₁ • xLim := add_comm _ _
        _ = (b₂ : H →L[ℂ] H) + μ₂ • xLim := h
        _ = (b₂ : H →L[ℂ] H) + μ₂ • xLim := rfl
    have hmem : xLim ∈ algB := by
      have hx : xLim = (μ₁ - μ₂)⁻¹ • ((b₂ : H →L[ℂ] H) - (b₁ : H →L[ℂ] H)) := by
        rw [← hsub, inv_smul_smul₀ (sub_ne_zero.mpr hne)]
      rw [hx]
      exact algB.smul_mem (algB.sub_mem b₂.2 b₁.2) _
    exact xLim_not_mem_algB hmem
  subst hμ
  exact ⟨Subtype.ext (add_right_cancel h), rfl⟩

/-- The unique linear extension `φ̃ : span(algB ∪ {xLim}) →ₗ[ℂ] B(H)` of `phiHom` with
`φ̃(xLim) = 0`. -/
noncomputable def phiTilde : spanWith algB xLim →ₗ[ℂ] (H →L[ℂ] H) where
  toFun s := (phiHom (mem_spanWith_decomp s).choose : H →L[ℂ] H)
  map_add' s₁ s₂ := by
    have h₁ := (mem_spanWith_decomp s₁).choose_spec
    have h₂ := (mem_spanWith_decomp s₂).choose_spec
    have h₁₂ := (mem_spanWith_decomp (s₁ + s₂)).choose_spec
    let b₁ := (mem_spanWith_decomp s₁).choose
    let b₂ := (mem_spanWith_decomp s₂).choose
    let b₁₂ := (mem_spanWith_decomp (s₁ + s₂)).choose
    obtain ⟨μ₁, hs₁⟩ := h₁
    obtain ⟨μ₂, hs₂⟩ := h₂
    obtain ⟨μ₁₂, hs₁₂⟩ := h₁₂
    have heq : (b₁₂ : H →L[ℂ] H) + μ₁₂ • xLim =
        ((b₁ + b₂ : algB) : H →L[ℂ] H) + (μ₁ + μ₂) • xLim := by
      rw [← hs₁₂]
      change (s₁ : H →L[ℂ] H) + (s₂ : H →L[ℂ] H) = _
      rw [hs₁, hs₂, add_smul]
      change _ = (b₁ : H →L[ℂ] H) + (b₂ : H →L[ℂ] H) + _
      abel
    have hb : b₁₂ = b₁ + b₂ := (spanWith_decomp_unique heq).1
    change (phiHom b₁₂ : H →L[ℂ] H) = (phiHom b₁ : H →L[ℂ] H) + (phiHom b₂ : H →L[ℂ] H)
    rw [hb, map_add]
    rfl
  map_smul' r s := by
    let b := (mem_spanWith_decomp s).choose
    let br := (mem_spanWith_decomp (r • s)).choose
    obtain ⟨μ, hs⟩ := (mem_spanWith_decomp s).choose_spec
    obtain ⟨μr, hsr⟩ := (mem_spanWith_decomp (r • s)).choose_spec
    have heq : (br : H →L[ℂ] H) + μr • xLim =
        ((r • b : algB) : H →L[ℂ] H) + (r * μ) • xLim := by
      rw [← hsr]
      change r • (s : H →L[ℂ] H) = _
      rw [hs, smul_add, mul_smul]
      rfl
    have hb : br = r • b := (spanWith_decomp_unique heq).1
    change (phiHom br : H →L[ℂ] H) = r • (phiHom b : H →L[ℂ] H)
    rw [hb, map_smul]
    rfl

lemma phiTilde_isExt_algA :
    IsLinearExtensionInto algB (algA : Set (H →L[ℂ] H)) phiHom xLim 0 phiTilde := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    exact (phiVal_spec (mem_spanWith_decomp s).choose).1
  · intro b hb
    let s : spanWith algB xLim := ⟨(b : H →L[ℂ] H), hb⟩
    obtain ⟨μ, hs⟩ := (mem_spanWith_decomp s).choose_spec
    have heq : ((mem_spanWith_decomp s).choose : H →L[ℂ] H) + μ • xLim =
        (b : H →L[ℂ] H) + (0 : ℂ) • xLim := by simpa [s] using hs.symm
    have hbeq := (spanWith_decomp_unique heq).1
    change (phiHom (mem_spanWith_decomp s).choose : H →L[ℂ] H) = (phiHom b : H →L[ℂ] H)
    rw [hbeq]
  · intro hx
    let s : spanWith algB xLim := ⟨xLim, hx⟩
    obtain ⟨μ, hs⟩ := (mem_spanWith_decomp s).choose_spec
    have heq : ((mem_spanWith_decomp s).choose : H →L[ℂ] H) + μ • xLim =
        ((0 : algB) : H →L[ℂ] H) + (1 : ℂ) • xLim := by simpa [s] using hs.symm
    have hbeq := (spanWith_decomp_unique heq).1
    change (phiHom (mem_spanWith_decomp s).choose : H →L[ℂ] H) = 0
    rw [hbeq, map_zero]
    rfl

lemma phiTilde_isExt_spanA :
    IsLinearExtensionInto algB (spanWith algA 0 : Set (H →L[ℂ] H)) phiHom xLim 0 phiTilde :=
  ⟨fun s => Submodule.subset_span (Or.inl (phiTilde_isExt_algA.1 s)),
   phiTilde_isExt_algA.2.1, phiTilde_isExt_algA.2.2⟩

/-- `phiTilde` fails `2`-positivity (in fact even `1`-positivity). -/
theorem not_isTwoPositive_phiTilde : ¬ IsTwoPositive phiTilde := by
  intro h2pos
  let b₀ : H →L[ℂ] H := projOp regOpenIio0
  have hb₀A : b₀ ∈ algA := projOp_mem_algA regOpenIio0
  have hb₀B : b₀ ∈ algB := algA_le_algB hb₀A
  have hxS : xLim ∈ spanWith algB xLim := Submodule.subset_span (Or.inr rfl)
  have hb₀S : b₀ ∈ spanWith algB xLim := Submodule.subset_span (Or.inl hb₀B)
  let s₀ : spanWith algB xLim := ⟨xLim, hxS⟩ - ⟨b₀, hb₀S⟩
  let S : Matrix (Fin 2) (Fin 2) (spanWith algB xLim) :=
    fun i j => if i = 0 ∧ j = 0 then s₀ else 0
  have hxsa : IsSelfAdjoint xLim :=
    (isSelfAdjoint_diagOp_iff xLimSeq_isBdd).mpr fun k => by
      simp only [xLimSeq]; split_ifs <;> simp
  have hb₀sa : IsSelfAdjoint b₀ := projOp_isSelfAdjoint regOpenIio0
  have hs₀_pos : OpLE b₀ xLim := by
    change OpLE (diagOp (projSeq regOpenIio0) (projSeq_isBdd regOpenIio0))
      (diagOp xLimSeq xLimSeq_isBdd)
    rw [opLE_diagOp_iff _ _ hb₀sa hxsa]
    intro k
    classical
    by_cases hk : k % 2 = 0
    · simp only [xLimSeq, hk, ↓reduceIte, Complex.one_re, projSeq]
      split_ifs <;> norm_num
    · have hodd : k = 2 * (k / 2) + 1 := by omega
      have hpos : ptSeq k ∈ regOpenIoi0.carrier := by
        rw [hodd]; exact ptSeq_odd_pos (k / 2)
      have hIoi : regOpenIoi0 ∈ uf k := mem_uf_of_ptSeq_mem hpos
      have hnIio : regOpenIio0 ∉ uf k :=
        (uf_isUltrafilter k).disjoint_not_mem
          (by rw [RegOpen.inf_comm]; exact regOpenIio0_inf_Ioi0) hIoi
      simp [xLimSeq, hk, projSeq, hnIio]
  have hSpos : IsMatrix2Positive (fun i j => (S i j : H →L[ℂ] H)) := by
    refine ⟨?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j
      · change star (xLim - b₀) = xLim - b₀
        exact hxsa.sub hb₀sa
      · simp [S]
      · simp [S]
      · simp [S]
    · intro v
      simp only [Fin.sum_univ_two, S]
      simpa [s₀] using hs₀_pos.2 (v 0)
  have hTpos := h2pos S hSpos
  have hphi_s₀ : phiTilde s₀ = -b₀ := by
    simp only [s₀, map_sub]
    rw [phiTilde_isExt_algA.2.2 hxS]
    have hbval : phiTilde ⟨b₀, hb₀S⟩ = (phiHom ⟨b₀, hb₀B⟩ : H →L[ℂ] H) :=
      phiTilde_isExt_algA.2.1 ⟨b₀, hb₀B⟩ hb₀S
    have hphib : (phiHom ⟨b₀, hb₀B⟩ : H →L[ℂ] H) = b₀ :=
      phiVal_eq_of_decomp hb₀A isC0Diag_zero (add_zero b₀).symm
    rw [hbval, hphib, zero_sub]
  let k₀ : ℕ := 2 * ratEnum.symm (-1 : ℚ)
  have hk₀_neg : ptSeq k₀ ∈ regOpenIio0.carrier := by
    change ptSeq (2 * ratEnum.symm (-1 : ℚ)) < 0
    rw [ptSeq_even, Equiv.apply_symm_apply]
    norm_num
  have hk₀_uf : regOpenIio0 ∈ uf k₀ := mem_uf_of_ptSeq_mem hk₀_neg
  have htest := hTpos.2 ![basisVec k₀, 0]
  have hsum_eq : (∑ i : Fin 2, ∑ j : Fin 2,
      @inner ℂ H _ (![basisVec k₀, (0 : H)] i) (phiTilde (S i j) (![basisVec k₀, (0 : H)] j))) =
      -@inner ℂ H _ (basisVec k₀) (b₀ (basisVec k₀)) := by
    have hS00 : S 0 0 = s₀ := rfl
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hS00, hphi_s₀,
      neg_apply, inner_neg_right, inner_zero_left, map_zero, inner_zero_right, add_zero]
  rw [hsum_eq, Complex.neg_re] at htest
  have hval : (@inner ℂ H _ (basisVec k₀) (b₀ (basisVec k₀))).re = 1 := by
    classical
    change (@inner ℂ H _ (basisVec k₀)
      (diagOp (projSeq regOpenIio0) (projSeq_isBdd regOpenIio0) (basisVec k₀))).re = 1
    rw [diagOp_basisVec, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_basisVec]
    simp [projSeq, hk₀_uf]
  linarith

theorem not_question1AWStar : ¬ Question1AWStar := fun h =>
  not_isTwoPositive_phiTilde
    (h H algA algB algA_isAWStar algB_isClosed algA_le_algB algB_subset_sotClosure
      phiHom phiHom_range phiHom_idem ℕ xNet xNet_mem_algB xNet_isSelfAdjoint
      ⟨1, xNet_norm_le⟩ xNet_mono xNet_commute xLim
      ⟨xLim_mem_sotClosure, xLim_not_mem_algB⟩ xNet_tendstoSOT
      algA 0 algA_isMASA
      (by rintro _ ⟨n, rfl⟩; rw [imageNet_eq_zero]; exact algA.zero_mem)
      zero_isLUB_imageNet phiTilde phiTilde_isExt_algA)

theorem not_question1MonotoneComplete : ¬ Question1MonotoneComplete := fun h =>
  not_isTwoPositive_phiTilde
    (h H algA algB algA_isMonotoneComplete algB_isClosed algA_le_algB algB_subset_sotClosure
      phiHom phiHom_range phiHom_idem ℕ xNet xNet_mem_algB xNet_isSelfAdjoint
      ⟨1, xNet_norm_le⟩ xNet_mono xNet_commute xLim
      ⟨xLim_mem_sotClosure, xLim_not_mem_algB⟩ xNet_tendstoSOT
      algA 0 algA_isMASA
      (by rintro _ ⟨n, rfl⟩; rw [imageNet_eq_zero]; exact algA.zero_mem)
      zero_isLUB_imageNet phiTilde phiTilde_isExt_algA)

theorem not_question2 : ¬ Question2 := fun h =>
  not_isTwoPositive_phiTilde
    (h H algA algB algA_isMonotoneComplete algB_isClosed algA_le_algB algB_subset_sotClosure
      phiHom phiHom_range phiHom_idem ℕ xNet xNet_mem_algB xNet_isSelfAdjoint
      ⟨1, xNet_norm_le⟩ xNet_mono xNet_commute xLim 0
      ⟨xLim_mem_sotClosure, xLim_not_mem_algB⟩ xNet_tendstoSOT
      zero_mem_sotClosure zero_tendstoSOT_imageNet
      phiTilde phiTilde_isExt_spanA)

end Mo104373Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_104373.main) := by
  rintro (h1 | h2 | h3)
  · exact Mo104373Proof.not_question1AWStar h1
  · exact Mo104373Proof.not_question1MonotoneComplete h2
  · exact Mo104373Proof.not_question2 h3
