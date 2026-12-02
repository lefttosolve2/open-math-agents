import OMAStatements.S_mo_385134

namespace Proof_S_mo_385134

open scoped BigOperators
open Module

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

abbrev q3 (V : Type*) [AddCommGroup V] [Module ℚ V] := V →ₗ[ℚ] ℚ

def q4 (P : Finset (q3 V)) (x : V) : Prop :=
  ∀ f ∈ P, 0 < f x

lemma q23 (P : Finset (q3 V)) (f : q3 V) (x : V)
    [DecidableEq (q3 V)] :
    q4 (insert f P) x ↔ 0 < f x ∧ q4 P x := by
  simp [q4, Finset.mem_insert, forall_eq_or_imp]

lemma small_step (P : Finset (q3 V)) {x : V} (hx : q4 P x) (y : V) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ t : ℚ, 0 < t → t < δ → q4 P (x + t • y) := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp [q4]⟩
  | @insert f P hf ih =>
    obtain ⟨hx₁, hx₂⟩ := (q23 P f x).mp hx
    obtain ⟨δ, hδ, hstep⟩ := ih hx₂
    have hden : 0 < |f y| + 1 := by positivity
    refine ⟨min δ (f x / (|f y| + 1)), lt_min hδ (div_pos hx₁ hden), ?_⟩
    intro t ht htδ
    rw [lt_min_iff] at htδ
    apply (q23 P f _).mpr
    refine ⟨?_, hstep t ht htδ.1⟩
    have htbound := (lt_div_iff₀ hden).mp htδ.2
    have hmul := mul_le_mul_of_nonneg_left (neg_abs_le (f y)) ht.le
    simp only [map_add, map_smul, smul_eq_mul]
    nlinarith

def cut (Q : Submodule ℚ V) {I : Type*} (l : I → q3 V) (Z : Set I) :
    Submodule ℚ V :=
  Q ⊓ ⨅ i : Z, LinearMap.ker (l i.1)

lemma q12 {Q : Submodule ℚ V} {I : Type*} {l : I → q3 V} {Z : Set I}
    {x : V} : x ∈ cut Q l Z ↔ x ∈ Q ∧ ∀ i ∈ Z, l i x = 0 := by
  simp [cut, Submodule.mem_iInf, Submodule.mem_inf]

lemma cut_mono {Q : Submodule ℚ V} {I : Type*} {l : I → q3 V} {Z W : Set I}
    (h : Z ⊆ W) : cut Q l W ≤ cut Q l Z :=
  fun _ hx => let ⟨hQ, hz⟩ := q12.mp hx
              q12.mpr ⟨hQ, fun i hi => hz i (h hi)⟩

lemma q38 [FiniteDimensional ℚ V] (Q : Submodule ℚ V) (f : q3 V)
    (hf : ∃ x ∈ Q, f x ≠ 0) :
    finrank ℚ ↥(Q ⊓ LinearMap.ker f) + 1 = finrank ℚ Q := by
  let g := f.domRestrict Q
  have hg : g ≠ 0 := by
    obtain ⟨x, hx, hn⟩ := hf
    intro he
    exact hn (LinearMap.congr_fun he ⟨x, hx⟩)
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero hg
  let e : ↥(LinearMap.ker g) ≃ₗ[ℚ] ↥(Q ⊓ LinearMap.ker f) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rwa [e.finrank_eq] at h

def q32 {I : Type*} (l : I → q3 V) (A : Set I) (x : V) : Prop :=
  ∀ i, 0 ≤ l i x ∧ (0 < l i x ↔ i ∈ A)

/-- The supports of vectors on which every form is nonnegative, ordered by inclusion. -/
def q0 {I : Type*} (l : I → q3 V) :=
  {A : Set I // ∃ x, q32 l A x}

noncomputable instance {I : Type*} [Finite I] (l : I → q3 V) : Fintype (q0 l) :=
  Fintype.ofFinite {A : Set I // ∃ x, q32 l A x}

lemma q14 {I : Type*} {l : I → q3 V} {A : Set I} {x : V}
    (hx : q32 l A x) (i : I) : l i x = 0 ↔ i ∉ A := by
  rw [← (hx i).2, not_lt]
  exact ⟨fun h => h.le, fun h => le_antisymm h (hx i).1⟩

noncomputable instance {I : Type*} [Finite I] (l : I → q3 V) : CompleteLattice (q0 l) := by
  classical
  letI : PartialOrder (q0 l) := inferInstanceAs
    (PartialOrder {A : Set I // ∃ x, q32 l A x})
  letI : SupSet (q0 l) := ⟨fun F => ⟨⋃ A ∈ F, A.1, by
    let x (A : q0 l) := Classical.choose A.2
    have hx (A : q0 l) : q32 l A.1 (x A) := Classical.choose_spec A.2
    let T := F.toFinset
    refine ⟨∑ A ∈ T, x A, fun i => ?_⟩
    have hn (A : q0 l) (_ : A ∈ T) : 0 ≤ l i (x A) := (hx A i).1
    rw [map_sum]
    refine ⟨Finset.sum_nonneg hn, ?_⟩
    simp only [Finset.sum_pos_iff_of_nonneg hn, Set.mem_iUnion₂]
    constructor
    · rintro ⟨A, hA, hi⟩
      exact ⟨A, by simpa [T] using hA, (hx A i).2.mp hi⟩
    · rintro ⟨A, hA, hi⟩
      exact ⟨A, by simpa [T] using hA, (hx A i).2.mpr hi⟩⟩⟩
  exact completeLatticeOfSup (q0 l) (by
    intro F
    exact ⟨fun A hA i hi => Set.mem_iUnion₂.mpr ⟨A, hA, hi⟩,
      fun A hA i hi => by
        obtain ⟨B, hB, hiB⟩ := Set.mem_iUnion₂.mp hi
        exact hA hB hiB⟩)

lemma support_le {I : Type*} [Finite I] {l : I → q3 V} {A B : q0 l} :
    A ≤ B ↔ A.1 ⊆ B.1 := Iff.rfl

lemma support_sup {I : Type*} [Finite I] {l : I → q3 V} (A B : q0 l) :
    (A ⊔ B).1 = A.1 ∪ B.1 := by
  obtain ⟨x, hx⟩ := A.2
  obtain ⟨y, hy⟩ := B.2
  let C : q0 l := ⟨A.1 ∪ B.1, x + y, by
    intro i
    rw [map_add]
    have hn := (hx i).1
    have hm := (hy i).1
    refine ⟨add_nonneg hn hm, ?_⟩
    rw [Set.mem_union, ← (hx i).2, ← (hy i).2]
    constructor
    · intro h
      by_contra! h'
      linarith [h'.1, h'.2]
    · rintro (h | h) <;> linarith⟩
  have hC : A ⊔ B = C := le_antisymm
    (sup_le (fun _ hi => Or.inl hi) (fun _ hi => Or.inr hi))
    (fun i hi => hi.elim (fun h => (support_le.mp le_sup_left) h)
      (fun h => (support_le.mp le_sup_right) h))
  rw [hC]

section Arrangement

variable [FiniteDimensional ℚ V]

def q9 (Q : Submodule ℚ V) (P : Finset (q3 V)) : Prop :=
  ∃ x ∈ Q, q4 P x

noncomputable def q16 (Q : Submodule ℚ V) (P : Finset (q3 V)) : ℤ :=
  open Classical in
  if q9 Q P then (-1) ^ finrank ℚ Q else 0

/-- A proper cut of a sign cell gives two cells of the same dimension and one of
codimension one. The three signed weights sum to the original q16. -/
lemma weight_split (Q : Submodule ℚ V) (P : Finset (q3 V)) (f : q3 V)
    [DecidableEq (q3 V)] :
    q16 Q P = q16 Q (insert f P) + q16 Q (insert (-f) P) +
      q16 (Q ⊓ LinearMap.ker f) P := by
  classical
  have hpos : q9 Q (insert f P) ↔ ∃ x ∈ Q, q4 P x ∧ 0 < f x := by
    simp only [q9, q23, and_comm]
  have hneg : q9 Q (insert (-f) P) ↔ ∃ x ∈ Q, q4 P x ∧ f x < 0 := by
    simp only [q9, q23, LinearMap.neg_apply, neg_pos]
    simp only [and_comm]
  have h₀ : q9 (Q ⊓ LinearMap.ker f) P ↔ ∃ x ∈ Q, q4 P x ∧ f x = 0 := by
    constructor
    · rintro ⟨x, ⟨hx, hz⟩, hP⟩
      exact ⟨x, hx, hP, hz⟩
    · rintro ⟨x, hx, hP, hz⟩
      exact ⟨x, ⟨hx, hz⟩, hP⟩
  by_cases hf : ∃ y ∈ Q, f y ≠ 0
  · have hz : (∃ x ∈ Q, q4 P x ∧ f x = 0) →
        (∃ x ∈ Q, q4 P x ∧ 0 < f x) ∧ (∃ x ∈ Q, q4 P x ∧ f x < 0) := by
      rintro ⟨x, hx, hPx, hfx⟩
      have step (y : V) (hy : y ∈ Q) :
          ∃ t : ℚ, 0 < t ∧ x + t • y ∈ Q ∧ q4 P (x + t • y) := by
        obtain ⟨δ, hδ, h⟩ := small_step P hPx y
        exact ⟨δ/2, by positivity, Q.add_mem hx (Q.smul_mem _ hy),
          h _ (by positivity) (by linarith)⟩
      obtain ⟨y, hy, hfy⟩ := hf
      obtain ⟨t, ht, htQ, htP⟩ := step y hy
      obtain ⟨u, hu, huQ, huP⟩ := step (-y) (Q.neg_mem hy)
      have h₁ : f (x + t • y) = t * f y := by simp [hfx]
      have h₂ : f (x + u • -y) = -(u * f y) := by simp [hfx]
      rcases lt_or_gt_of_ne hfy with h | h
      · exact ⟨⟨_, huQ, huP, by rw [h₂]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hu h)⟩,
          ⟨_, htQ, htP, by rw [h₁]; exact mul_neg_of_pos_of_neg ht h⟩⟩
      · exact ⟨⟨_, htQ, htP, by rw [h₁]; exact mul_pos ht h⟩,
          ⟨_, huQ, huP, by rw [h₂]; exact neg_neg_of_pos (mul_pos hu h)⟩⟩
    have hm : (∃ x ∈ Q, q4 P x ∧ 0 < f x) →
        (∃ x ∈ Q, q4 P x ∧ f x < 0) → (∃ x ∈ Q, q4 P x ∧ f x = 0) := by
      rintro ⟨x, hx, hPx, hfx⟩ ⟨y, hy, hPy, hfy⟩
      refine ⟨(-f y) • x + (f x) • y,
        Q.add_mem (Q.smul_mem _ hx) (Q.smul_mem _ hy), ?_, ?_⟩
      · intro g hg
        simp only [map_add, map_smul, smul_eq_mul]
        exact add_pos (mul_pos (neg_pos.mpr hfy) (hPx g hg)) (mul_pos hfx (hPy g hg))
      · simp only [map_add, map_smul, smul_eq_mul]
        ring
    by_cases H₀ : ∃ x ∈ Q, q4 P x ∧ f x = 0
    · obtain ⟨Hpos, Hneg⟩ := hz H₀
      have H : q9 Q P := by
        obtain ⟨x, hx, hPx, _⟩ := H₀
        exact ⟨x, hx, hPx⟩
      have hr := q38 Q f hf
      simp only [q16, H, hpos.mpr Hpos, hneg.mpr Hneg, h₀.mpr H₀, if_true, ← hr, pow_succ]
      ring
    · by_cases Hpos : ∃ x ∈ Q, q4 P x ∧ 0 < f x
      · have Hneg : ¬ ∃ x ∈ Q, q4 P x ∧ f x < 0 := fun h => H₀ (hm Hpos h)
        have H : q9 Q P := by
          obtain ⟨x, hx, hPx, _⟩ := Hpos
          exact ⟨x, hx, hPx⟩
        simp [q16, hpos, hneg, h₀, H, Hpos, Hneg, H₀]
      · have H : q9 Q P ↔ ∃ x ∈ Q, q4 P x ∧ f x < 0 := by
          constructor
          · rintro ⟨x, hx, hPx⟩
            exact ⟨x, hx, hPx, lt_of_not_ge fun h => (eq_or_lt_of_le h).elim
              (fun e => H₀ ⟨x, hx, hPx, e.symm⟩) (fun h' => Hpos ⟨x, hx, hPx, h'⟩)⟩
          · rintro ⟨x, hx, hPx, _⟩
            exact ⟨x, hx, hPx⟩
        simp [q16, hpos, hneg, h₀, H, Hpos, H₀]
  · have hz (x : V) (hx : x ∈ Q) : f x = 0 :=
      not_ne_iff.mp (fun hn => hf ⟨x, hx, hn⟩)
    have hq : Q ⊓ LinearMap.ker f = Q := inf_eq_left.mpr fun x hx => hz x hx
    have Hpos : ¬ ∃ x ∈ Q, q4 P x ∧ 0 < f x := by
      rintro ⟨x, hx, _, hp⟩
      rw [hz x hx] at hp
      exact (lt_irrefl 0 hp).elim
    have Hneg : ¬ ∃ x ∈ Q, q4 P x ∧ f x < 0 := by
      rintro ⟨x, hx, _, hp⟩
      rw [hz x hx] at hp
      exact (lt_irrefl 0 hp).elim
    rw [hq]
    simp [q16, hpos, hneg, Hpos, Hneg]

def q20 [DecidableEq (q3 V)] (f : q3 V) : Ordering → Finset (q3 V)
  | .lt => {-f}
  | .eq => ∅
  | .gt => {f}

def q6 {I : Type*} [Fintype I] [DecidableEq (q3 V)]
    (l : I → q3 V) (s : I → Ordering) : Finset (q3 V) :=
  Finset.univ.biUnion fun i => q20 (l i) (s i)

omit [FiniteDimensional ℚ V] in
lemma q13 {I : Type*} [Fintype I] [DecidableEq (q3 V)]
    (l : I → q3 V) (s : I → Ordering) (g : q3 V) :
    g ∈ q6 l s ↔ ∃ i, g ∈ q20 (l i) (s i) := by
  simp [q6]

def q1 (a : ℚ) : Ordering → Prop
  | .lt => a < 0
  | .eq => a = 0
  | .gt => 0 < a

lemma q40 {a : ℚ} {s t : Ordering}
    (hs : q1 a s) (ht : q1 a t) : s = t := by
  cases s <;> cases t <;> simp_all [q1] <;> linarith

noncomputable def q2 {I : Type*} [Fintype I] [DecidableEq (q3 V)]
    (Q : Submodule ℚ V) (P : Finset (q3 V)) (l : I → q3 V) (s : I → Ordering) : ℤ :=
  q16 (cut Q l {i | s i = .eq}) (P ∪ q6 l s)

omit [FiniteDimensional ℚ V] in
lemma q24 {I : Type*} [Fintype I] [DecidableEq (q3 V)]
    (Q : Submodule ℚ V) (P : Finset (q3 V)) (l : I → q3 V) (s : I → Ordering) :
    q9 (cut Q l {i | s i = .eq}) (P ∪ q6 l s) ↔
    ∃ x ∈ Q, q4 P x ∧ ∀ i, q1 (l i x) (s i) := by
  constructor
  · rintro ⟨x, hx, hs⟩
    obtain ⟨hQ, hz⟩ := q12.mp hx
    refine ⟨x, hQ, fun g hg => hs g (Finset.mem_union_left _ hg), fun i => ?_⟩
    cases hi : s i with
    | lt =>
      have h := hs (-l i) (Finset.mem_union_right _ ((q13 l s _).mpr
        ⟨i, by simp [hi, q20]⟩))
      simpa [q1] using h
    | eq => exact hz i hi
    | gt =>
      exact hs (l i) (Finset.mem_union_right _ ((q13 l s _).mpr
        ⟨i, by simp [hi, q20]⟩))
  · rintro ⟨x, hx, hP, hs⟩
    refine ⟨x, q12.mpr ⟨hx, fun i hi => ?_⟩, ?_⟩
    · change s i = .eq at hi
      simpa [hi, q1] using hs i
    ·
      intro g hg
      rcases Finset.mem_union.mp hg with h | h
      · exact hP g h
      obtain ⟨i, hi⟩ := (q13 l s g).mp h
      specialize hs i
      cases hsi : s i <;> simp_all [q20, q1]

omit [FiniteDimensional ℚ V] in
set_option maxHeartbeats 800000 in
lemma cellValue_reindex {I J : Type*} [Fintype I] [Fintype J] [DecidableEq (q3 V)]
    (Q : Submodule ℚ V) (P : Finset (q3 V)) (e : I ≃ J)
    (l : J → q3 V) (s : I → Ordering) :
    q2 Q P (l ∘ e) s = q2 Q P l (s ∘ e.symm) := by
  have hcut : cut Q (l ∘ e) {i | s i = .eq} = cut Q l {i | (s ∘ e.symm) i = .eq} := by
    ext x
    simp only [q12, Function.comp_apply, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, fun j hj => by simpa using h (e.symm j) hj⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, fun i hi => h (e i) (by simpa using hi)⟩
  have hcond : q6 (l ∘ e) s = q6 l (s ∘ e.symm) := by
    ext g
    simp only [q13, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ => ⟨e i, by simpa using hi⟩,
      fun ⟨j, hj⟩ => ⟨e.symm j, by simpa using hj⟩⟩
  rw [q2, q2, hcut, hcond]

lemma option_split {I : Type*} [Fintype I] [DecidableEq (q3 V)]
    (Q : Submodule ℚ V) (P : Finset (q3 V))
    (l : Option I → q3 V) (s : I → Ordering) :
    (∑ t : Ordering, q2 Q P l (Option.elim · t s)) =
      q2 Q P (l ∘ some) s := by
  let S := cut Q (l ∘ some) {i | s i = .eq}
  let T := P ∪ q6 (l ∘ some) s
  have hcut (t : Ordering) :
      cut Q l {i | Option.elim i t s = .eq} =
        S ⊓ (if t = .eq then LinearMap.ker (l none) else ⊤) := by
    ext x
    cases t <;> simp [S, q12, Option.forall, Submodule.mem_inf, and_left_comm, and_comm]
  have hforms (t : Ordering) :
      P ∪ q6 l (Option.elim · t s) = q20 (l none) t ∪ T := by
    ext g
    simp [T, q13, Option.exists, or_left_comm]
  have henum : (Finset.univ : Finset Ordering) = {.gt, .lt, .eq} := by decide
  simp only [henum, Finset.sum_insert (by decide : Ordering.gt ∉ ({.lt, .eq} : Finset Ordering)),
    Finset.sum_insert (by decide : Ordering.lt ∉ ({.eq} : Finset Ordering)), Finset.sum_singleton,
    q2, hcut, hforms]
  simp only [show Ordering.gt ≠ Ordering.eq by decide, show Ordering.lt ≠ Ordering.eq by decide,
    if_false, if_true, inf_top_eq, q20, Finset.empty_union, Finset.singleton_union]
  rw [weight_split S T (l none)]
  ring

open Classical in
lemma sum_cells {I : Type*} [Fintype I] [DecidableEq (q3 V)]
    (Q : Submodule ℚ V) (P : Finset (q3 V)) (l : I → q3 V) :
    (∑ s : I → Ordering, q2 Q P l s) = q16 Q P := by
  classical
  refine Fintype.induction_empty_option
    (P := fun J _ => ∀ m : J → q3 V, (∑ s, q2 Q P m s) = q16 Q P)
    ?_ ?_ ?_ I l
  · intro J K _ e ih m
    let : Fintype J := Fintype.ofEquiv K e.symm
    exact (Fintype.sum_equiv (e.arrowCongr (Equiv.refl Ordering))
      (q2 Q P (m ∘ e)) (q2 Q P m)
      (cellValue_reindex Q P e m)).symm.trans (ih (m ∘ e))
  · intro m
    rw [Fintype.sum_unique]
    have hcut (s : PEmpty → Ordering) : cut Q m {i | s i = .eq} = Q := by
      ext x
      simp [q12]
    have hforms (s : PEmpty → Ordering) : q6 m s = ∅ := by
      ext g
      simp [q13]
    simp only [q2, hcut, hforms, Finset.union_empty]
  · intro J _ ih m
    let : DecidableEq (Option J) := Classical.decEq (Option J)
    let e : ((i : Option J) → Ordering) ≃ ((J → Ordering) × Ordering) :=
      Equiv.piOptionEquivProd.trans (Equiv.prodComm _ _)
    calc
      (∑ s, q2 Q P m s) =
          ∑ p : (J → Ordering) × Ordering, q2 Q P m (Option.elim · p.2 p.1) := by
        apply Fintype.sum_equiv e
        intro s
        congr 1
        funext i
        cases i <;> rfl
      _ = ∑ s, q2 Q P (m ∘ some) s := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun s _ => option_split Q P m s
      _ = q16 Q P := ih (m ∘ some)

omit [FiniteDimensional ℚ V] in
lemma q15 {I : Type*} [DecidableEq (q3 V)] (l : I → q3 V)
    (N : Finset I) (x : V) :
    q4 (N.image fun i => -l i) x ↔ ∀ i ∈ N, l i x < 0 := by
  simp only [q4, Finset.forall_mem_image, LinearMap.neg_apply, neg_pos]

noncomputable def q8 {I : Type*} [Fintype I] [DecidableEq (q3 V)]
    (Q : Submodule ℚ V) (l : I → q3 V) (N W : Finset I) : ℤ :=
  open Classical in
  ∑ s : I → Ordering,
    if (∀ i ∈ N, s i = .lt) ∧ (∀ i ∈ W, s i ≠ .lt) then q2 Q ∅ l s else 0

lemma q41 {I : Type*} [Fintype I] [DecidableEq (q3 V)]
    (Q : Submodule ℚ V) (l : I → q3 V) (N : Finset I) (x : V) (hx : x ∈ Q)
    (hpos : ∀ i ∈ N, 0 < l i x) :
    q8 Q l N ∅ = (-1) ^ finrank ℚ Q := by
  classical
  let P := N.image fun i => -l i
  have hn : q9 Q P := ⟨-x, Q.neg_mem hx, (q15 l N _).mpr
    fun i hi => by simpa using neg_neg_of_pos (hpos i hi)⟩
  have hw : q16 Q P = (-1) ^ finrank ℚ Q := by simp [q16, hn]
  rw [← hw, ← sum_cells Q P l]
  unfold q8
  apply Finset.sum_congr rfl
  intro s hs
  simp only [Finset.notMem_empty, false_implies, implies_true, and_true]
  by_cases h : ∀ i ∈ N, s i = .lt
  · rw [if_pos h]
    have hF : q9 (cut Q l {i | s i = .eq}) (∅ ∪ q6 l s) ↔
         q9 (cut Q l {i | s i = .eq}) (P ∪ q6 l s) := by
      rw [q24, q24]
      constructor
      · rintro ⟨y, hy, _, hys⟩
        refine ⟨y, hy, (q15 l N y).mpr ?_, hys⟩
        intro i hi
        simpa [h i hi, q1] using hys i
      · rintro ⟨y, hy, _, hys⟩
        exact ⟨y, hy, by simp [q4], hys⟩
    simp only [q2, q16, hF]
  · rw [if_neg h]
    have hF : ¬ q9 (cut Q l {i | s i = .eq}) (P ∪ q6 l s) := by
      rw [q24]
      rintro ⟨y, _, hy, hys⟩
      apply h
      intro i hi
      exact q40 (hys i) ((q15 l N y).mp hy i hi)
    simp [q2, q16, hF]

omit [FiniteDimensional ℚ V] in
lemma q33 {I : Type*} [Fintype I] [DecidableEq I] [DecidableEq (q3 V)]
    (Q : Submodule ℚ V) (l : I → q3 V) (N W : Finset I) (j : I) :
    q8 Q l N (insert j W) =
      q8 Q l N W - q8 Q l (insert j N) W := by
  classical
  unfold q8
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [Finset.mem_insert, forall_eq_or_imp]
  by_cases hn : ∀ i ∈ N, s i = .lt <;>
    by_cases hw : ∀ i ∈ W, s i ≠ .lt <;>
    by_cases hj : s j = .lt <;> simp [hn, hw, hj] <;> ring

open Classical in
/-- A weak sign restriction subtracts the contribution of the opposite strict sign.
All simultaneous strict negative restrictions are feasible at the negative of the given vector. -/
lemma restrictedSum_eq {I : Type*} [Fintype I] [DecidableEq (q3 V)]
    (Q : Submodule ℚ V) (l : I → q3 V) (N W : Finset I) (x : V) (hx : x ∈ Q)
    (hpos : ∀ i, 0 < l i x) :
    q8 Q l N W = if W = ∅ then (-1) ^ finrank ℚ Q else 0 := by
  classical
  induction W using Finset.induction_on generalizing N with
  | empty => simpa using q41 Q l N x hx (fun i _ => hpos i)
  | @insert i W hi ih =>
    rw [q33, ih, ih]
    simp

omit [FiniteDimensional ℚ V] in
lemma q17 {I : Type*} (l : I → q3 V) (A : Set I) (x : V)
    [DecidablePred (· ∈ A)] :
    q32 l A x ↔ ∀ i, q1 (l i x) (if i ∈ A then .gt else .eq) := by
  constructor
  · intro h i
    by_cases hi : i ∈ A
    · simpa [hi, q1] using (h i).2.mpr hi
    · simpa [hi, q1] using (q14 h i).2 hi
  · intro h i
    specialize h i
    by_cases hi : i ∈ A
    · simp [hi, q1] at h
      simp [hi, h, h.le]
    · simp [hi, q1] at h
      simp [hi, h]

noncomputable def q30 {I : Type*} (l : I → q3 V) (A : q0 l) : ℕ :=
  finrank ℚ (cut ⊤ l A.1ᶜ)

lemma q37 {I : Type*} [Fintype I] [Nonempty I]
    (l : I → q3 V) (x : V) (hx : ∀ i, 0 < l i x) :
    (∑ A : q0 l, (-1 : ℤ) ^ q30 l A) = 0 := by
  classical
  let OK (s : I → Ordering) :=
    (∀ i, s i ≠ .lt) ∧ ∃ y : V, ∀ i, q1 (l i y) (s i)
  let pattern (A : q0 l) (i : I) : Ordering := if i ∈ A.1 then .gt else .eq
  have hok (A : q0 l) : OK (pattern A) := by
    refine ⟨fun i => by by_cases h : i ∈ A.1 <;> simp [pattern, h], ?_⟩
    obtain ⟨y, hy⟩ := A.2
    exact ⟨y, (q17 l A.1 y).mp hy⟩
  have normalize (s : {s // OK s}) (i : I) (d : Decidable (i ∈ {j | s.1 j = .gt})) :
      @ite Ordering (i ∈ {j | s.1 j = .gt}) d .gt .eq = s.1 i := by
    have hn := s.2.1 i
    have hcases : s.1 i = .eq ∨ s.1 i = .gt := by
      cases hi : s.1 i <;> simp_all
    rcases hcases with he | hg
    · have h : i ∉ {j | s.1 j = .gt} := by simp [he]
      exact (if_neg h).trans he.symm
    · have h : i ∈ {j | s.1 j = .gt} := hg
      exact (if_pos h).trans hg.symm
  let Aof (s : {s // OK s}) : q0 l := ⟨{i | s.1 i = .gt}, by
    obtain ⟨y, hy⟩ := s.2.2
    refine ⟨y, (q17 l _ y).mpr ?_⟩
    intro i
    exact (normalize s i _).symm ▸ hy i⟩
  let e : q0 l ≃ {s // OK s} :=
    { toFun := fun A => ⟨pattern A, hok A⟩
      invFun := Aof
      left_inv := by
        intro A
        apply Subtype.ext
        ext i
        by_cases h : i ∈ A.1 <;> simp [Aof, pattern, h]
      right_inv := by
        intro s
        apply Subtype.ext
        funext i
        exact normalize s i _ }
  have hsum := restrictedSum_eq (⊤ : Submodule ℚ V) l ∅ Finset.univ x (by simp) hx
  have hU : (Finset.univ : Finset I) ≠ ∅ := Finset.univ_nonempty.ne_empty
  simp only [hU, if_false] at hsum
  rw [← hsum]
  have hvalue (s : I → Ordering) :
      (if ∀ i, s i ≠ .lt then q2 ⊤ ∅ l s else 0) =
        if OK s then (-1 : ℤ) ^ finrank ℚ (cut ⊤ l {i | s i = .eq}) else 0 := by
    have hf : q9 (cut (⊤ : Submodule ℚ V) l {i | s i = .eq}) (∅ ∪ q6 l s) ↔
        ∃ y, ∀ i, q1 (l i y) (s i) := by
      rw [q24]
      simp [q4]
    by_cases h : ∀ i, s i ≠ .lt
    · rw [if_pos h, q2, q16]
      by_cases h' : ∃ y, ∀ i, q1 (l i y) (s i)
      · rw [if_pos (hf.mpr h'), if_pos (show OK s from ⟨h, h'⟩)]
      · rw [if_neg (fun hf' => h' (hf.mp hf')), if_neg (show ¬ OK s from fun hs => h' hs.2)]
    · rw [if_neg h, if_neg (show ¬ OK s from fun hs => h hs.1)]
  simp only [q8, Finset.notMem_empty, false_implies, implies_true,
    Finset.mem_univ, true_implies, true_and, hvalue]
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p := OK) (Finset.univ.filter OK) (fun _ => by simp)]
  apply Fintype.sum_equiv e
  intro A
  have he : {i | (e A).1 i = .eq} = A.1ᶜ := by
    ext i
    change ((if i ∈ A.1 then Ordering.gt else Ordering.eq) = Ordering.eq) ↔ i ∉ A.1
    by_cases hi : i ∈ A.1 <;> simp [hi]
  rw [q30, he]

end Arrangement

section Intervals

variable [FiniteDimensional ℚ V]
variable {I : Type*} [Fintype I] (l : I → q3 V)

abbrev q22 (B : q0 l) := cut ⊤ l B.1ᶜ

abbrev q21 (A B : q0 l) := ↥(B.1 \ A.1)

def q11 (A B : q0 l) (i : q21 l A B) : q3 ↥(q22 l B) :=
  (l i.1).domRestrict _

def q36 (A B : q0 l) (C : Set.Icc A B) : q0 (q11 l A B) :=
  ⟨Subtype.val ⁻¹' C.1.1, by
    obtain ⟨x, hx⟩ := C.1.2
    have hxB : x ∈ q22 l B := q12.mpr
      ⟨Submodule.mem_top, fun i hi => (q14 hx i).2 (fun hc => hi (C.2.2 hc))⟩
    exact ⟨⟨x, hxB⟩, fun i => hx i.1⟩⟩

/-- A small step from a witness for the lower endpoint restores its positive coordinates
while keeping the zero coordinates of the upper endpoint. -/
noncomputable def fromLocal (A B : q0 l) (hAB : A ≤ B)
    (S : q0 (q11 l A B)) : Set.Icc A B := by
  classical
  let C : Set I := A.1 ∪ Subtype.val '' S.1
  have hAC : A.1 ⊆ C := Set.subset_union_left
  have hCB : C ⊆ B.1 := by
    rintro i (hi | ⟨j, _, rfl⟩)
    · exact hAB hi
    · exact j.2.1
  refine ⟨⟨C, ?_⟩, hAC, hCB⟩
  obtain ⟨x, hx⟩ := A.2
  obtain ⟨y, hy⟩ := S.2
  let P := A.1.toFinset.image l
  have hxP : q4 P x := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hg
    exact (hx i).2.mpr (by simpa using hi)
  obtain ⟨δ, hδ, hstep⟩ := small_step P hxP (y : V)
  let t := δ / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htδ : t < δ := by dsimp [t]; linarith
  refine ⟨x + t • (y : V), fun i => ?_⟩
  by_cases hi : i ∈ A.1
  · have hp := hstep t ht htδ (l i) (Finset.mem_image.mpr ⟨i, by simpa using hi, rfl⟩)
    exact ⟨hp.le, iff_of_true hp (hAC hi)⟩
  have hxi := (q14 hx i).2 hi
  by_cases hb : i ∈ B.1
  · let j : q21 l A B := ⟨i, hb, hi⟩
    have hval : l i (x + t • (y : V)) = t * q11 l A B j y := by
      simp [hxi, j, q11]
    have hmem : i ∈ C ↔ j ∈ S.1 := by
      change i ∈ A.1 ∪ Subtype.val '' S.1 ↔ j ∈ S.1
      simp only [Set.mem_union, hi, false_or, Set.mem_image]
      exact ⟨fun ⟨k, hk, he⟩ => (show k = j from Subtype.ext he) ▸ hk,
        fun hk => ⟨j, hk, rfl⟩⟩
    rw [hval]
    exact ⟨mul_nonneg ht.le (hy j).1,
      (mul_pos_iff_of_pos_left ht).trans ((hy j).2.trans hmem.symm)⟩
  · have hyi : l i (y : V) = 0 := (q12.mp y.2).2 i hb
    simp [hxi, hyi, show i ∉ C from fun h => hb (hCB h)]

noncomputable def q29 (A B : q0 l) (hAB : A ≤ B) :
    Set.Icc A B ≃ q0 (q11 l A B) where
  toFun := q36 l A B
  invFun := fromLocal l A B hAB
  left_inv := by
    intro C
    apply Subtype.ext
    apply Subtype.ext
    ext i
    change i ∈ A.1 ∪ Subtype.val '' (Subtype.val ⁻¹' C.1.1 :
      Set (q21 l A B)) ↔ i ∈ C.1.1
    constructor
    · rintro (hi | ⟨j, hj, rfl⟩)
      · exact C.2.1 hi
      · exact hj
    · intro hi
      by_cases ha : i ∈ A.1
      · exact Or.inl ha
      · exact Or.inr ⟨⟨i, C.2.2 hi, ha⟩, hi, rfl⟩
  right_inv := by
    intro S
    apply Subtype.ext
    ext j
    change j.1 ∈ A.1 ∪ Subtype.val '' S.1 ↔ j ∈ S.1
    simp only [Set.mem_union, j.2.2, false_or, Set.mem_image]
    exact ⟨fun ⟨k, hk, he⟩ => (show k = j from Subtype.ext he) ▸ hk,
        fun hk => ⟨j, hk, rfl⟩⟩

omit [FiniteDimensional ℚ V] in
lemma q42 (A B : q0 l) (C : Set.Icc A B) :
    q30 (q11 l A B) (q36 l A B C) = q30 l C.1 := by
  let Q := q22 l B
  let P := cut ⊤ (q11 l A B) (q36 l A B C).1ᶜ
  have he : P.map Q.subtype = q22 l C.1 := by
    ext x
    change (∃ y ∈ P, (y : V) = x) ↔ x ∈ q22 l C.1
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine q12.mpr ⟨Submodule.mem_top, fun i hi => ?_⟩
      by_cases hb : i ∈ B.1
      · let j : q21 l A B := ⟨i, hb, fun ha => hi (C.2.1 ha)⟩
        exact (q12.mp hy).2 j hi
      · exact (q12.mp y.2).2 i hb
    · intro hx
      have hsub : B.1ᶜ ⊆ C.1.1ᶜ := fun _ hi hc => hi (C.2.2 hc)
      have hxQ : x ∈ Q := cut_mono hsub hx
      refine ⟨⟨x, hxQ⟩, q12.mpr ⟨Submodule.mem_top, fun j hj => ?_⟩, rfl⟩
      exact (q12.mp hx).2 j.1 hj
  change finrank ℚ P = finrank ℚ (q22 l C.1)
  rw [← he, Submodule.finrank_map_subtype_eq]

omit [FiniteDimensional ℚ V] [Fintype I] in
lemma q34 (A B : q0 l) :
    ∃ y : q22 l B, ∀ j, 0 < q11 l A B j y := by
  obtain ⟨x, hx⟩ := B.2
  exact ⟨⟨x, q12.mpr ⟨Submodule.mem_top, fun i hi => (q14 hx i).2 hi⟩⟩,
    fun j => (hx j.1).2.mpr j.2.1⟩

omit [FiniteDimensional ℚ V] in
lemma q27 {A B : q0 l} (h : A < B) : Nonempty (q21 l A B) := by
  classical
  have h' : ¬ B.1 ⊆ A.1 := not_le_of_gt h
  obtain ⟨i, hb, ha⟩ := Set.not_subset.mp h'
  exact ⟨⟨i, hb, ha⟩⟩

open Classical in
lemma q35 {A B : q0 l} (h : A < B) :
    ∑ C : Set.Icc A B, (-1 : ℤ) ^ q30 l C.1 = 0 := by
  classical
  let := q27 l h
  obtain ⟨y, hy⟩ := q34 l A B
  rw [← q37 (q11 l A B) y hy]
  apply Fintype.sum_equiv (q29 l A B h.le)
  intro C
  exact congrArg (fun n : ℕ => (-1 : ℤ) ^ n) (q42 l A B C).symm

omit [FiniteDimensional ℚ V] in
lemma first_boundary {I : Type*} [Fintype I] (m : I → q3 V) (x y : V)
    (hx : ∀ i, 0 < m i x) (hy : ∃ i, m i y < 0) :
    ∃ t : ℚ, 0 < t ∧ (∀ i, 0 ≤ m i (x + t • y)) ∧ ∃ i, m i (x + t • y) = 0 := by
  classical
  let N := Finset.univ.filter fun i => m i y < 0
  have hN : N.Nonempty := by
    obtain ⟨i, hi⟩ := hy
    exact ⟨i, by simp [N, hi]⟩
  let r (i : I) := m i x / (-m i y)
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image N r hN
  have hjy : m j y < 0 := (Finset.mem_filter.mp hj).2
  have hr : 0 < r j := div_pos (hx j) (neg_pos.mpr hjy)
  refine ⟨r j, hr, ?_, j, ?_⟩
  · intro i
    simp only [map_add, map_smul, smul_eq_mul]
    by_cases hiy : m i y < 0
    · have hm := hmin i (by simp [N, hiy])
      have hm' := (le_div_iff₀ (neg_pos.mpr hiy)).mp hm
      linarith
    · exact add_nonneg (hx i).le (mul_nonneg hr.le (le_of_not_gt hiy))
  · have hj' := div_mul_cancel₀ (m j x) (ne_of_gt (neg_pos.mpr hjy))
    simp only [map_add, map_smul, smul_eq_mul]
    change r j * (-m j y) = m j x at hj'
    calc
      m j x + r j * m j y = m j x - r j * (-m j y) := by ring
      _ = 0 := by rw [hj', sub_self]

/-- If there are only two possible supports, a direction tangent to one bounding
hyperplane must be tangent to every bounding hyperplane. -/
lemma q44 {W : Type*} [AddCommGroup W] [Module ℚ W]
    {J : Type*} [Fintype J] (m : J → q3 W) (x : W) (hx : ∀ j, 0 < m j x)
    (h2 : ∀ S : q0 m, S.1 = ∅ ∨ S.1 = Set.univ) (i : J) :
    cut ⊤ m Set.univ = LinearMap.ker (m i) := by
  ext y
  rw [q12]
  simp only [Submodule.mem_top, Set.mem_univ, true_implies, true_and, LinearMap.mem_ker]
  refine ⟨fun h => h i, fun hy j => ?_⟩
  have fail (z : W) (hzi : m i z = 0) (hzj : m j z < 0) : False := by
    obtain ⟨t, _, ht, k, hk⟩ := first_boundary m x z hx ⟨j, hzj⟩
    let S : q0 m := ⟨{a | 0 < m a (x + t • z)}, x + t • z,
      fun a => ⟨ht a, Iff.rfl⟩⟩
    have hSi : i ∈ S.1 := by
      change 0 < m i (x + t • z)
      simpa [hzi] using hx i
    have hSk : k ∉ S.1 := by change ¬ 0 < m k (x + t • z); rw [hk]; exact lt_irrefl _
    rcases h2 S with hs | hs
    · rwa [hs] at hSi
    · exact hSk (hs.symm ▸ Set.mem_univ _)
  rcases lt_trichotomy (m j y) 0 with h | h | h
  · exact (fail y hy h).elim
  · exact h
  · exact (fail (-y) (by simp [hy]) (by simpa using neg_neg_of_pos h)).elim

lemma rank_cover {A B : q0 l} (h : A ⋖ B) : q30 l B = q30 l A + 1 := by
  classical
  let J := q21 l A B
  let m := q11 l A B
  obtain ⟨i⟩ := q27 l h.1
  obtain ⟨x, hx⟩ := q34 l A B
  have h2 (S : q0 m) : S.1 = ∅ ∨ S.1 = Set.univ := by
    let C := (q29 l A B h.1.le).symm S
    have hs : q36 l A B C = S := (q29 l A B h.1.le).apply_symm_apply S
    have hc : C.1 = A ∨ C.1 = B := by
      rcases eq_or_lt_of_le C.2.1 with ha | ha
      · exact Or.inl ha.symm
      rcases eq_or_lt_of_le C.2.2 with hb | hb
      · exact Or.inr hb
      · exact (h.2 ha hb).elim
    rw [← hs]
    rcases hc with ha | hb
    · left
      ext j
      change j.1 ∈ C.1.1 ↔ j ∈ (∅ : Set J)
      rw [ha]
      simp [j.2.2]
    · right
      ext j
      change j.1 ∈ C.1.1 ↔ j ∈ (Set.univ : Set J)
      rw [hb]
      simp [j.2.1]
  let C : Set.Icc A B := ⟨A, le_rfl, h.1.le⟩
  have hc : (q36 l A B C).1ᶜ = Set.univ := by
    ext j
    change j.1 ∉ A.1 ↔ j ∈ (Set.univ : Set J)
    simp [j.2.2]
  have hr := q42 l A B C
  change finrank ℚ (cut ⊤ m (q36 l A B C).1ᶜ) = q30 l A at hr
  rw [hc, q44 m x hx h2 i] at hr
  have hmi : m i ≠ 0 := by
    intro he
    exact (ne_of_gt (hx i)) (LinearMap.congr_fun he x)
  rw [← hr]
  exact (Module.Dual.finrank_ker_add_one_of_ne_zero hmi).symm

lemma interval_parity {A B : q0 l} (h : A < B) :
    {C | A ≤ C ∧ C ≤ B ∧ Even (q30 l C)}.ncard =
    {C | A ≤ C ∧ C ≤ B ∧ Odd (q30 l C)}.ncard := by
  classical
  let T := (Set.Icc A B).toFinset
  have hT : ∑ C ∈ T, (-1 : ℤ) ^ q30 l C = 0 := by
    rw [Finset.sum_subtype (p := fun C => C ∈ Set.Icc A B) T (fun _ => Set.mem_toFinset)]
    exact q35 l h
  have he : {C | A ≤ C ∧ C ≤ B ∧ Even (q30 l C)} =
      (↑(T.filter fun C => Even (q30 l C)) : Set (q0 l)) := by
    ext C
    simp [T, Set.mem_Icc, and_assoc]
  have ho : {C | A ≤ C ∧ C ≤ B ∧ Odd (q30 l C)} =
      (↑(T.filter fun C => Odd (q30 l C)) : Set (q0 l)) := by
    ext C
    simp [T, Set.mem_Icc, and_assoc]
  have hterm (C : q0 l) : (-1 : ℤ) ^ q30 l C =
      (if Even (q30 l C) then (1 : ℤ) else 0) - (if Odd (q30 l C) then 1 else 0) := by
    by_cases hC : Even (q30 l C)
    · simp [hC, hC.neg_one_pow, Nat.not_odd_iff_even.mpr hC]
    · have ho := Nat.not_even_iff_odd.mp hC
      simp [hC, ho, ho.neg_one_pow]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_boole, sub_eq_zero] at hT
  rw [he, ho, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact_mod_cast hT

lemma support_eulerian {I V : Type} [Fintype I] [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (l : I → q3 V) : OMA.S_mo_385134.Eulerian (q0 l) :=
  ⟨q30 l, fun _ _ => rank_cover l, fun _ _ => interval_parity l⟩

end Intervals

end Linear

section Embedding

variable {L : Type} [Lattice L]

inductive q10 (L : Type)
  | coord : L → q10 L
  | upper : L → L → q10 L
  | meet : L → L → q10 L

private def constraintEquiv : q10 L ≃ L ⊕ ((L × L) ⊕ (L × L)) where
  toFun
    | .coord i => .inl i
    | .upper i j => .inr (.inl (i, j))
    | .meet i j => .inr (.inr (i, j))
  invFun
    | .inl i => .coord i
    | .inr (.inl (i, j)) => .upper i j
    | .inr (.inr (i, j)) => .meet i j
  left_inv := by intro i; cases i <;> rfl
  right_inv := by rintro (i | (⟨i, j⟩ | ⟨i, j⟩)) <;> rfl

noncomputable instance [Fintype L] : Fintype (q10 L) :=
  Fintype.ofEquiv _ constraintEquiv.symm

def q19 (i : L) : q3 (L → ℚ) := LinearMap.proj i

/-- The inequalities make the zero coordinates of a feasible vector upward closed
and closed under meets. -/
noncomputable def q31 : q10 L → q3 (L → ℚ) :=
  open Classical in
  fun
  | .coord i => q19 i
  | .upper i j => if i ≤ j then (2 : ℚ) • q19 i - q19 j else 0
  | .meet i j => (2 : ℚ) • (q19 i + q19 j) - q19 (i ⊓ j)

@[simp] lemma forms_coord (i : L) (x : L → ℚ) : q31 (.coord i) x = x i := rfl

open Classical in
lemma q25 (i j : L) (x : L → ℚ) :
    q31 (.upper i j) x = if i ≤ j then 2 * x i - x j else 0 := by
  classical
  by_cases h : i ≤ j <;> simp [q31, h, q19]

@[simp] lemma forms_meet (i j : L) (x : L → ℚ) :
    q31 (.meet i j) x = 2 * (x i + x j) - x (i ⊓ j) := by
  simp [q31, q19, mul_add]

noncomputable def q7 (a i : L) : ℚ :=
  open Classical in if a ≤ i then 0 else 1

lemma indicator_nonneg (a : L) (k : q10 L) : 0 ≤ q31 k (q7 a) := by
  classical
  cases k with
  | coord i =>
    by_cases hi : a ≤ i <;> simp [q7, hi]
  | upper i j =>
    rw [q25]
    by_cases h : i ≤ j
    · by_cases hi : a ≤ i
      · simp [h, q7, hi, hi.trans h]
      · by_cases hj : a ≤ j <;> norm_num [h, q7, hi, hj]
    · simp [h]
  | meet i j =>
    by_cases hi : a ≤ i <;> by_cases hj : a ≤ j <;>
      norm_num [q7, hi, hj, le_inf_iff]

noncomputable def q18 (a : L) : q0 (q31 (L := L)) :=
  ⟨{k | 0 < q31 k (q7 a)}, q7 a, fun k => ⟨indicator_nonneg a k, Iff.rfl⟩⟩

@[simp] lemma q5 (a i : L) :
    q10.coord i ∈ (q18 a).1 ↔ ¬ a ≤ i := by
  classical
  change 0 < q7 a i ↔ _
  by_cases h : a ≤ i <;> simp [q7, h]

@[simp] lemma q26 (a i j : L) :
    q10.upper i j ∈ (q18 a).1 ↔ i ≤ j ∧ ¬ a ≤ i := by
  classical
  change 0 < q31 (.upper i j) (q7 a) ↔ _
  rw [q25]
  by_cases h : i ≤ j
  · by_cases hi : a ≤ i
    · simp [h, q7, hi, hi.trans h]
    · by_cases hj : a ≤ j <;> norm_num [h, q7, hi, hj]
  · simp [h]

@[simp] lemma q28 (a i j : L) :
    q10.meet i j ∈ (q18 a).1 ↔ ¬ a ≤ i ∨ ¬ a ≤ j := by
  classical
  change 0 < q31 (.meet i j) (q7 a) ↔ _
  by_cases hi : a ≤ i <;> by_cases hj : a ≤ j <;>
    norm_num [q7, hi, hj, le_inf_iff]

variable [Fintype L]

lemma q43 {a b : L} : q18 a ≤ q18 b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hn
    have ha : q10.coord b ∈ (q18 a).1 := (q5 _ _).2 hn
    exact (q5 _ _).1 (h ha) le_rfl
  · intro h k hk
    have lift (i : L) (hi : ¬ a ≤ i) : ¬ b ≤ i := fun hb => hi (h.trans hb)
    cases k with
    | coord i => exact (q5 _ _).2 (lift i ((q5 _ _).1 hk))
    | upper i j =>
      rw [q26] at hk ⊢
      exact ⟨hk.1, lift i hk.2⟩
    | meet i j =>
      rw [q28] at hk ⊢
      exact hk.imp (lift i) (lift j)

lemma embed_sup (a b : L) : q18 (a ⊔ b) = q18 a ⊔ q18 b := by
  classical
  apply Subtype.ext
  rw [support_sup]
  ext k
  cases k <;> simp only [Set.mem_union, q5, q26, q28,
    sup_le_iff, not_and_or] <;> tauto

lemma embed_inf (a b : L) : q18 (a ⊓ b) = q18 a ⊓ q18 b := by
  classical
  apply le_antisymm
  · exact le_inf (q43.mpr inf_le_left) (q43.mpr inf_le_right)
  · let C := q18 a ⊓ q18 b
    have hCa : C ≤ q18 a := inf_le_left
    have hCb : C ≤ q18 b := inf_le_right
    obtain ⟨x, hx⟩ := C.2
    have hnon (i : L) : 0 ≤ x i := (hx (.coord i)).1
    have ha : x a = 0 := (q14 hx (.coord a)).2
      (fun h => (q5 _ _).1 (hCa h) le_rfl)
    have hb : x b = 0 := (q14 hx (.coord b)).2
      (fun h => (q5 _ _).1 (hCb h) le_rfl)
    have hab : x (a ⊓ b) = 0 := by
      have h := (hx (.meet a b)).1
      rw [forms_meet, ha, hb] at h
      linarith [hnon (a ⊓ b)]
    have hzero (i : L) (hi : a ⊓ b ≤ i) : x i = 0 := by
      have h := (hx (.upper (a ⊓ b) i)).1
      rw [q25, if_pos hi, hab] at h
      linarith [hnon i]
    change C.1 ⊆ (q18 (a ⊓ b)).1
    intro k hk
    have hpos := (hx k).2.mpr hk
    cases k with
    | coord i =>
      rw [q5]
      intro hi
      rw [forms_coord, hzero i hi] at hpos
      exact (lt_irrefl _ hpos)
    | upper i j =>
      rw [q26]
      by_cases hij : i ≤ j
      · refine ⟨hij, fun hi => ?_⟩
        rw [q25, if_pos hij, hzero i hi, hzero j (hi.trans hij)] at hpos
        linarith
      · rw [q25, if_neg hij] at hpos
        exact (lt_irrefl _ hpos).elim
    | meet i j =>
      rw [q28]
      by_contra! h
      rw [forms_meet, hzero i h.1, hzero j h.2] at hpos
      linarith [hnon (i ⊓ j)]

noncomputable def embedding : LatticeHom L (q0 (q31 (L := L))) where
  toFun := q18
  map_sup' := embed_sup
  map_inf' := embed_inf

lemma q39 : Function.Injective (embedding (L := L)) := by
  intro a b h
  change q18 a = q18 b at h
  exact le_antisymm (q43.mp h.le) (q43.mp h.ge)

end Embedding

end Proof_S_mo_385134

open Proof_S_mo_385134 in
theorem OMA.solution : type_of% @OMA.S_mo_385134.main := by
  intro L _ _
  exact ⟨q0 (q31 (L := L)), inferInstance, inferInstance,
    embedding, q39, support_eulerian q31⟩

