import OMAStatements.S_mo_492423

namespace Mo492423Proof

open OMA.S_mo_492423

/-! ### Section 1: Boolean algebra and finitely additive probability helpers -/

lemma univ_mem {Ω : Type*} (P : FinAddProb Ω) : Set.univ ∈ P.𝒜 := by
  simpa using P.compl_mem P.empty_mem

lemma inter_mem {Ω : Type*} (P : FinAddProb Ω) {A B : Set Ω}
    (hA : A ∈ P.𝒜) (hB : B ∈ P.𝒜) : A ∩ B ∈ P.𝒜 := by
  have h : A ∩ B = (Aᶜ ∪ Bᶜ)ᶜ := by ext ω; simp [not_or]
  rw [h]
  exact P.compl_mem (P.union_mem (P.compl_mem hA) (P.compl_mem hB))

lemma diff_mem {Ω : Type*} (P : FinAddProb Ω) {A B : Set Ω}
    (hA : A ∈ P.𝒜) (hB : B ∈ P.𝒜) : A \ B ∈ P.𝒜 :=
  inter_mem P hA (P.compl_mem hB)

lemma prob_diff {Ω : Type*} (P : FinAddProb Ω) {A B : Set Ω}
    (hA : A ∈ P.𝒜) (hB : B ∈ P.𝒜) (hBA : B ⊆ A) :
    P.prob (A \ B) = P.prob A - P.prob B := by
  have hun : B ∪ (A \ B) = A := Set.union_diff_cancel hBA
  have hdisj : Disjoint B (A \ B) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1
  have h := P.prob_union hB (diff_mem P hA hB) hdisj
  rw [hun] at h
  linarith

lemma prob_mono {Ω : Type*} (P : FinAddProb Ω) {A B : Set Ω}
    (hA : A ∈ P.𝒜) (hB : B ∈ P.𝒜) (hAB : A ⊆ B) : P.prob A ≤ P.prob B := by
  have h := prob_diff P hB hA hAB
  have hnn := P.prob_nonneg (diff_mem P hB hA)
  linarith

lemma prob_le_one {Ω : Type*} (P : FinAddProb Ω) {A : Set Ω} (hA : A ∈ P.𝒜) :
    P.prob A ≤ 1 := by
  have h := prob_mono P hA (univ_mem P) (Set.subset_univ A)
  rwa [P.prob_univ] at h

lemma prob_union_le {Ω : Type*} (P : FinAddProb Ω) {A B : Set Ω}
    (hA : A ∈ P.𝒜) (hB : B ∈ P.𝒜) : P.prob (A ∪ B) ≤ P.prob A + P.prob B := by
  have hun : A ∪ B = A ∪ (B \ A) := by ext ω; simp
  have hdisj : Disjoint A (B \ A) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1
  rw [hun, P.prob_union hA (diff_mem P hB hA) hdisj]
  have hle := prob_mono P (diff_mem P hB hA) hB Set.diff_subset
  linarith

/-! ### Section 2: List unions, finite atoms, and SimpleFun theory -/

def listUnion {Ω : Type*} : List (Set Ω) → Set Ω
  | [] => ∅
  | A :: xs => A ∪ listUnion xs

lemma mem_listUnion {Ω : Type*} {xs : List (Set Ω)} {ω : Ω} :
    ω ∈ listUnion xs ↔ ∃ U ∈ xs, ω ∈ U := by
  induction xs with
  | nil => simp [listUnion]
  | cons A xs ih =>
    simp only [listUnion, Set.mem_union, List.mem_cons, exists_eq_or_imp, ih]

lemma listUnion_mem {Ω : Type*} (P : FinAddProb Ω) {xs : List (Set Ω)}
    (hxs : ∀ U ∈ xs, U ∈ P.𝒜) : listUnion xs ∈ P.𝒜 := by
  induction xs with
  | nil => exact P.empty_mem
  | cons A xs ih =>
    exact P.union_mem (hxs A (by simp)) (ih fun U hU => hxs U (by simp [hU]))

lemma prob_listUnion {Ω : Type*} (P : FinAddProb Ω) {xs : List (Set Ω)}
    (hxs : ∀ U ∈ xs, U ∈ P.𝒜) (hdisj : xs.Pairwise Disjoint) :
    P.prob (listUnion xs) = (xs.map P.prob).sum := by
  induction xs with
  | nil => simp [listUnion, P.prob_empty]
  | cons A xs ih =>
    rw [List.pairwise_cons] at hdisj
    have hA : A ∈ P.𝒜 := hxs A (by simp)
    have hxs' : ∀ U ∈ xs, U ∈ P.𝒜 := fun U hU => hxs U (by simp [hU])
    have hd : Disjoint A (listUnion xs) := by
      refine Set.disjoint_left.mpr fun ω hωA hωU => ?_
      rw [mem_listUnion] at hωU
      rcases hωU with ⟨U, hU, hωU⟩
      exact Set.disjoint_left.mp (hdisj.1 U hU) hωA hωU
    simp only [listUnion, List.map_cons, List.sum_cons]
    rw [P.prob_union hA (listUnion_mem P hxs') hd, ih hxs' hdisj.2]

def atoms {Ω : Type*} : List (Set Ω) → List (Set Ω)
  | [] => [Set.univ]
  | E :: L => (atoms L).map (· ∩ E) ++ (atoms L).map (· ∩ Eᶜ)

lemma atoms_mem {Ω : Type*} (P : FinAddProb Ω) {L : List (Set Ω)}
    (hL : ∀ E ∈ L, E ∈ P.𝒜) : ∀ U ∈ atoms L, U ∈ P.𝒜 := by
  induction L with
  | nil =>
    intro U hU
    simp only [atoms, List.mem_singleton] at hU
    rw [hU]
    exact univ_mem P
  | cons E L ih =>
    have hE : E ∈ P.𝒜 := hL E (by simp)
    have ih' := ih fun A hA => hL A (by simp [hA])
    intro U hU
    simp only [atoms, List.mem_append, List.mem_map] at hU
    rcases hU with ⟨V, hV, rfl⟩ | ⟨V, hV, rfl⟩
    · exact inter_mem P (ih' V hV) hE
    · exact inter_mem P (ih' V hV) (P.compl_mem hE)

lemma atoms_pairwise_disjoint {Ω : Type*} (L : List (Set Ω)) :
    (atoms L).Pairwise Disjoint := by
  induction L with
  | nil => simp [atoms]
  | cons E L ih =>
    simp only [atoms]
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact ih.imp fun h => h.mono Set.inter_subset_left Set.inter_subset_left
    · rw [List.pairwise_map]
      exact ih.imp fun h => h.mono Set.inter_subset_left Set.inter_subset_left
    · intro A hA B hB
      simp only [List.mem_map] at hA hB
      rcases hA with ⟨U, _, rfl⟩
      rcases hB with ⟨V, _, rfl⟩
      exact Set.disjoint_left.mpr fun ω h1 h2 => h2.2 h1.2

lemma atoms_cover {Ω : Type*} (L : List (Set Ω)) (ω : Ω) :
    ∃ U ∈ atoms L, ω ∈ U := by
  induction L with
  | nil => exact ⟨Set.univ, by simp [atoms], trivial⟩
  | cons E L ih =>
    rcases ih with ⟨U, hU, hωU⟩
    by_cases hE : ω ∈ E
    · exact ⟨U ∩ E, by simp [atoms]; left; exact ⟨U, hU, rfl⟩, ⟨hωU, hE⟩⟩
    · exact ⟨U ∩ Eᶜ, by simp [atoms]; right; exact ⟨U, hU, rfl⟩, ⟨hωU, hE⟩⟩

lemma atoms_subset_or_disjoint {Ω : Type*} {L : List (Set Ω)} :
    ∀ E ∈ L, ∀ U ∈ atoms L, U ⊆ E ∨ Disjoint U E := by
  induction L with
  | nil => intro E hE; simp at hE
  | cons A L ih =>
    intro E hE U hU
    simp only [List.mem_cons] at hE
    simp only [atoms, List.mem_append, List.mem_map] at hU
    rcases hE with rfl | hEL
    · rcases hU with ⟨V, _, rfl⟩ | ⟨V, _, rfl⟩
      · exact Or.inl Set.inter_subset_right
      · exact Or.inr (Set.disjoint_left.mpr fun ω h1 h2 => h1.2 h2)
    · rcases hU with ⟨V, hV, rfl⟩ | ⟨V, hV, rfl⟩
      · rcases ih E hEL V hV with hsub | hdisj
        · exact Or.inl (Set.inter_subset_left.trans hsub)
        · exact Or.inr (hdisj.mono_left Set.inter_subset_left)
      · rcases ih E hEL V hV with hsub | hdisj
        · exact Or.inl (Set.inter_subset_left.trans hsub)
        · exact Or.inr (hdisj.mono_left Set.inter_subset_left)

lemma list_sum_map_filter {α : Type*} (xs : List α) (p : α → Bool) (f : α → ℝ) :
    ((xs.filter p).map f).sum = (xs.map fun x => if p x then f x else 0).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [h, ih]

lemma list_sum_map_le {α : Type*} {xs : List α} {f g : α → ℝ}
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

lemma list_sum_map_mul_left {α : Type*} (xs : List α) (c : ℝ) (f : α → ℝ) :
    c * (xs.map f).sum = (xs.map fun x => c * f x).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [mul_add, ih]

lemma finset_sum_list_sum {α ι : Type*} (s : Finset ι) (xs : List α) (f : ι → α → ℝ) :
    ∑ i ∈ s, (xs.map (f i)).sum = (xs.map fun x => ∑ i ∈ s, f i x).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

lemma prob_eq_atoms_sum {Ω : Type*} (P : FinAddProb Ω) {L : List (Set Ω)}
    (hL : ∀ A ∈ L, A ∈ P.𝒜) {E : Set Ω} (hEL : E ∈ L) :
    letI := Classical.propDecidable
    P.prob E = ((atoms L).map fun U => if U ⊆ E then P.prob U else 0).sum := by
  classical
  let filt := (atoms L).filter (fun U => decide (U ⊆ E))
  have hEq : E = listUnion filt := by
    ext ω
    rw [mem_listUnion]
    constructor
    · intro hωE
      rcases atoms_cover L ω with ⟨U, hU, hωU⟩
      have hsub : U ⊆ E := by
        rcases atoms_subset_or_disjoint E hEL U hU with hs | hd
        · exact hs
        · exact False.elim (Set.disjoint_left.mp hd hωU hωE)
      exact ⟨U, List.mem_filter.mpr ⟨hU, decide_eq_true hsub⟩, hωU⟩
    · rintro ⟨U, hU, hωU⟩
      have hsub : U ⊆ E := of_decide_eq_true (List.mem_filter.mp hU).2
      exact hsub hωU
  have hmem : ∀ U ∈ filt, U ∈ P.𝒜 := fun U hU => atoms_mem P hL U (List.mem_filter.mp hU).1
  have hdisj : filt.Pairwise Disjoint := (atoms_pairwise_disjoint L).filter _
  conv_lhs => rw [hEq]
  rw [prob_listUnion P hmem hdisj, list_sum_map_filter]
  congr 1
  apply List.map_congr_left
  intro U _
  by_cases h : U ⊆ E <;> simp [h]

lemma simple_integral_mono {Ω : Type*} (P : FinAddProb Ω)
    {s₁ s₂ : SimpleFun P.𝒜} (hle : ∀ ω, s₁.eval ω ≤ s₂.eval ω) :
    s₁.integral P ≤ s₂.integral P := by
  classical
  let L : List (Set Ω) := List.ofFn s₁.set ++ List.ofFn s₂.set
  have hL : ∀ A ∈ L, A ∈ P.𝒜 := by
    intro A hA
    simp only [L, List.mem_append, List.mem_ofFn] at hA
    rcases hA with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact s₁.mem i
    · exact s₂.mem j
  have h1 : s₁.integral P =
      ((atoms L).map fun U => P.prob U * ∑ i : Fin s₁.n, if U ⊆ s₁.set i then s₁.val i else 0).sum := by
    simp only [SimpleFun.integral]
    have hstep : ∀ i : Fin s₁.n,
        s₁.val i * P.prob (s₁.set i) =
          ((atoms L).map fun U => if U ⊆ s₁.set i then s₁.val i * P.prob U else 0).sum := by
      intro i
      have hmemL : s₁.set i ∈ L := by
        simp only [L, List.mem_append, List.mem_ofFn]
        exact Or.inl ⟨i, rfl⟩
      rw [prob_eq_atoms_sum P hL hmemL, list_sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro U _
      by_cases h : U ⊆ s₁.set i <;> simp [h]
    simp_rw [hstep]
    rw [finset_sum_list_sum]
    congr 1
    apply List.map_congr_left
    intro U _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : U ⊆ s₁.set i <;> simp [h, mul_comm]
  have h2 : s₂.integral P =
      ((atoms L).map fun U => P.prob U * ∑ j : Fin s₂.n, if U ⊆ s₂.set j then s₂.val j else 0).sum := by
    simp only [SimpleFun.integral]
    have hstep : ∀ j : Fin s₂.n,
        s₂.val j * P.prob (s₂.set j) =
          ((atoms L).map fun U => if U ⊆ s₂.set j then s₂.val j * P.prob U else 0).sum := by
      intro j
      have hmemL : s₂.set j ∈ L := by
        simp only [L, List.mem_append, List.mem_ofFn]
        exact Or.inr ⟨j, rfl⟩
      rw [prob_eq_atoms_sum P hL hmemL, list_sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro U _
      by_cases h : U ⊆ s₂.set j <;> simp [h]
    simp_rw [hstep]
    rw [finset_sum_list_sum]
    congr 1
    apply List.map_congr_left
    intro U _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : U ⊆ s₂.set j <;> simp [h, mul_comm]
  rw [h1, h2]
  apply list_sum_map_le
  intro U hU
  by_cases hne : U.Nonempty
  · rcases hne with ⟨ω, hωU⟩
    have hp : 0 ≤ P.prob U := P.prob_nonneg (atoms_mem P hL U hU)
    apply mul_le_mul_of_nonneg_left _ hp
    have he1 : ∑ i : Fin s₁.n, (if U ⊆ s₁.set i then s₁.val i else 0) = s₁.eval ω := by
      simp only [SimpleFun.eval]
      apply Finset.sum_congr rfl
      intro i _
      have hmemL : s₁.set i ∈ L := by
        simp only [L, List.mem_append, List.mem_ofFn]; exact Or.inl ⟨i, rfl⟩
      have hiff : U ⊆ s₁.set i ↔ ω ∈ s₁.set i := by
        constructor
        · intro hs; exact hs hωU
        · intro hω
          rcases atoms_subset_or_disjoint (s₁.set i) hmemL U hU with hs | hd
          · exact hs
          · exact False.elim (Set.disjoint_left.mp hd hωU hω)
      by_cases h : ω ∈ s₁.set i
      · simp [Set.indicator, h, hiff.mpr h]
      · simp [Set.indicator, h, mt hiff.mp h]
    have he2 : ∑ j : Fin s₂.n, (if U ⊆ s₂.set j then s₂.val j else 0) = s₂.eval ω := by
      simp only [SimpleFun.eval]
      apply Finset.sum_congr rfl
      intro j _
      have hmemL : s₂.set j ∈ L := by
        simp only [L, List.mem_append, List.mem_ofFn]; exact Or.inr ⟨j, rfl⟩
      have hiff : U ⊆ s₂.set j ↔ ω ∈ s₂.set j := by
        constructor
        · intro hs; exact hs hωU
        · intro hω
          rcases atoms_subset_or_disjoint (s₂.set j) hmemL U hU with hs | hd
          · exact hs
          · exact False.elim (Set.disjoint_left.mp hd hωU hω)
      by_cases h : ω ∈ s₂.set j
      · simp [Set.indicator, h, hiff.mpr h]
      · simp [Set.indicator, h, mt hiff.mp h]
    rw [he1, he2]
    exact hle ω
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, P.prob_empty]
    simp

lemma simple_integral_congr {Ω : Type*} (P : FinAddProb Ω)
    {s₁ s₂ : SimpleFun P.𝒜} (heq : ∀ ω, s₁.eval ω = s₂.eval ω) :
    s₁.integral P = s₂.integral P :=
  le_antisymm
    (simple_integral_mono P fun ω => le_of_eq (heq ω))
    (simple_integral_mono P fun ω => le_of_eq (heq ω).symm)

def simpleZero {Ω : Type*} (P : FinAddProb Ω) : SimpleFun P.𝒜 where
  n := 0
  val := Fin.elim0
  set := Fin.elim0
  mem := fun i => i.elim0

lemma simpleZero_eval {Ω : Type*} (P : FinAddProb Ω) (ω : Ω) :
    (simpleZero P).eval ω = 0 := by
  change ∑ i : Fin 0, ((simpleZero P).set i).indicator (fun _ => (simpleZero P).val i) ω = 0
  simp

lemma simpleZero_integral {Ω : Type*} (P : FinAddProb Ω) :
    (simpleZero P).integral P = 0 := by
  change ∑ i : Fin 0, (simpleZero P).val i * P.prob ((simpleZero P).set i) = 0
  simp

def simpleConst {Ω : Type*} (P : FinAddProb Ω) (c : ℝ) : SimpleFun P.𝒜 where
  n := 1
  val := fun _ => c
  set := fun _ => Set.univ
  mem := fun _ => univ_mem P

lemma simpleConst_eval {Ω : Type*} (P : FinAddProb Ω) (c : ℝ) (ω : Ω) :
    (simpleConst P c).eval ω = c := by
  change ∑ _i : Fin 1, (Set.univ : Set Ω).indicator (fun _ => c) ω = c
  simp

lemma simpleConst_integral {Ω : Type*} (P : FinAddProb Ω) (c : ℝ) :
    (simpleConst P c).integral P = c := by
  change ∑ _i : Fin 1, c * P.prob Set.univ = c
  simp [P.prob_univ]

def simpleInd {Ω : Type*} (P : FinAddProb Ω) (c : ℝ) {A : Set Ω} (hA : A ∈ P.𝒜) :
    SimpleFun P.𝒜 where
  n := 1
  val := fun _ => c
  set := fun _ => A
  mem := fun _ => hA

lemma simpleInd_eval {Ω : Type*} (P : FinAddProb Ω) (c : ℝ) {A : Set Ω} (hA : A ∈ P.𝒜) (ω : Ω) :
    (simpleInd P c hA).eval ω = A.indicator (fun _ => c) ω := by
  change ∑ _i : Fin 1, A.indicator (fun _ => c) ω = A.indicator (fun _ => c) ω
  simp

lemma simpleInd_integral {Ω : Type*} (P : FinAddProb Ω) (c : ℝ) {A : Set Ω} (hA : A ∈ P.𝒜) :
    (simpleInd P c hA).integral P = c * P.prob A := by
  change ∑ _i : Fin 1, c * P.prob A = c * P.prob A
  simp

def simpleAdd {Ω : Type*} {P : FinAddProb Ω} (s₁ s₂ : SimpleFun P.𝒜) : SimpleFun P.𝒜 where
  n := s₁.n + s₂.n
  val := Fin.addCases s₁.val s₂.val
  set := Fin.addCases s₁.set s₂.set
  mem := fun i => by
    by_cases h : i.val < s₁.n
    · have heq : i = Fin.castAdd s₂.n ⟨i.val, h⟩ := by ext; simp
      rw [heq, Fin.addCases_left]
      exact s₁.mem ⟨i.val, h⟩
    · have hlt : i.val - s₁.n < s₂.n := by omega
      have heq : i = Fin.natAdd s₁.n ⟨i.val - s₁.n, hlt⟩ := by ext; simp; omega
      rw [heq, Fin.addCases_right]
      exact s₂.mem ⟨i.val - s₁.n, hlt⟩

lemma simpleAdd_eval {Ω : Type*} {P : FinAddProb Ω} (s₁ s₂ : SimpleFun P.𝒜) (ω : Ω) :
    (simpleAdd s₁ s₂).eval ω = s₁.eval ω + s₂.eval ω := by
  change ∑ i : Fin (s₁.n + s₂.n),
      Set.indicator (Fin.addCases (motive := fun _ => Set Ω) s₁.set s₂.set i)
        (fun _ => Fin.addCases (motive := fun _ => ℝ) s₁.val s₂.val i) ω =
      s₁.eval ω + s₂.eval ω
  rw [Fin.sum_univ_add]
  simp only [SimpleFun.eval]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> simp [Fin.addCases_left, Fin.addCases_right]

lemma simpleAdd_integral {Ω : Type*} {P : FinAddProb Ω} (s₁ s₂ : SimpleFun P.𝒜) :
    (simpleAdd s₁ s₂).integral P = s₁.integral P + s₂.integral P := by
  change ∑ i : Fin (s₁.n + s₂.n),
      Fin.addCases (motive := fun _ => ℝ) s₁.val s₂.val i *
        P.prob (Fin.addCases (motive := fun _ => Set Ω) s₁.set s₂.set i) =
      s₁.integral P + s₂.integral P
  rw [Fin.sum_univ_add]
  simp only [SimpleFun.integral]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> simp [Fin.addCases_left, Fin.addCases_right]

def simpleSmul {Ω : Type*} {P : FinAddProb Ω} (c : ℝ) (s : SimpleFun P.𝒜) : SimpleFun P.𝒜 where
  n := s.n
  val := fun i => c * s.val i
  set := s.set
  mem := s.mem

lemma simpleSmul_eval {Ω : Type*} {P : FinAddProb Ω} (c : ℝ) (s : SimpleFun P.𝒜) (ω : Ω) :
    (simpleSmul c s).eval ω = c * s.eval ω := by
  simp only [simpleSmul, SimpleFun.eval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : ω ∈ s.set i <;> simp [Set.indicator, h]

lemma simpleSmul_integral {Ω : Type*} {P : FinAddProb Ω} (c : ℝ) (s : SimpleFun P.𝒜) :
    (simpleSmul c s).integral P = c * s.integral P := by
  simp only [simpleSmul, SimpleFun.integral, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

def simpleSub {Ω : Type*} {P : FinAddProb Ω} (s₁ s₂ : SimpleFun P.𝒜) : SimpleFun P.𝒜 :=
  simpleAdd s₁ (simpleSmul (-1) s₂)

lemma simpleSub_eval {Ω : Type*} {P : FinAddProb Ω} (s₁ s₂ : SimpleFun P.𝒜) (ω : Ω) :
    (simpleSub s₁ s₂).eval ω = s₁.eval ω - s₂.eval ω := by
  rw [simpleSub, simpleAdd_eval, simpleSmul_eval]; ring

lemma simpleSub_integral {Ω : Type*} {P : FinAddProb Ω} (s₁ s₂ : SimpleFun P.𝒜) :
    (simpleSub s₁ s₂).integral P = s₁.integral P - s₂.integral P := by
  rw [simpleSub, simpleAdd_integral, simpleSmul_integral]; ring

def simpleMul {Ω : Type*} (P : FinAddProb Ω) (s₁ s₂ : SimpleFun P.𝒜) : SimpleFun P.𝒜 where
  n := s₁.n * s₂.n
  val := fun k => s₁.val (finProdFinEquiv.symm k).1 * s₂.val (finProdFinEquiv.symm k).2
  set := fun k => s₁.set (finProdFinEquiv.symm k).1 ∩ s₂.set (finProdFinEquiv.symm k).2
  mem := fun k => inter_mem P (s₁.mem _) (s₂.mem _)

lemma simpleMul_eval {Ω : Type*} (P : FinAddProb Ω) (s₁ s₂ : SimpleFun P.𝒜) (ω : Ω) :
    (simpleMul P s₁ s₂).eval ω = s₁.eval ω * s₂.eval ω := by
  change ∑ k : Fin (s₁.n * s₂.n),
      (s₁.set (finProdFinEquiv.symm k).1 ∩ s₂.set (finProdFinEquiv.symm k).2).indicator
        (fun _ => s₁.val (finProdFinEquiv.symm k).1 * s₂.val (finProdFinEquiv.symm k).2) ω =
      s₁.eval ω * s₂.eval ω
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply, SimpleFun.eval]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h1 : ω ∈ s₁.set i <;> by_cases h2 : ω ∈ s₂.set j <;> simp [Set.indicator, h1, h2]

lemma simpleMul_integral {Ω : Type*} (P : FinAddProb Ω) (s₁ s₂ : SimpleFun P.𝒜) :
    (simpleMul P s₁ s₂).integral P =
      ∑ i : Fin s₁.n, ∑ j : Fin s₂.n,
        (s₁.val i * s₂.val j) * P.prob (s₁.set i ∩ s₂.set j) := by
  change ∑ k : Fin (s₁.n * s₂.n),
      (s₁.val (finProdFinEquiv.symm k).1 * s₂.val (finProdFinEquiv.symm k).2) *
        P.prob (s₁.set (finProdFinEquiv.symm k).1 ∩ s₂.set (finProdFinEquiv.symm k).2) = _
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]

def simpleFinSum {Ω : Type*} (P : FinAddProb Ω) :
    (n : ℕ) → (ℕ → SimpleFun P.𝒜) → SimpleFun P.𝒜
  | 0, _ => simpleZero P
  | n + 1, f => simpleAdd (simpleFinSum P n f) (f n)

lemma simpleFinSum_eval {Ω : Type*} (P : FinAddProb Ω) (n : ℕ) (f : ℕ → SimpleFun P.𝒜) (ω : Ω) :
    (simpleFinSum P n f).eval ω = ∑ i ∈ Finset.range n, (f i).eval ω := by
  induction n with
  | zero => simp [simpleFinSum, simpleZero_eval]
  | succ n ih =>
    rw [simpleFinSum, simpleAdd_eval, ih, Finset.sum_range_succ]

lemma simpleFinSum_integral {Ω : Type*} (P : FinAddProb Ω) (n : ℕ) (f : ℕ → SimpleFun P.𝒜) :
    (simpleFinSum P n f).integral P = ∑ i ∈ Finset.range n, (f i).integral P := by
  induction n with
  | zero => simp [simpleFinSum, simpleZero_integral]
  | succ n ih =>
    rw [simpleFinSum, simpleAdd_integral, ih, Finset.sum_range_succ]

lemma simple_preimage_mem {Ω : Type*} (P : FinAddProb Ω) (s : SimpleFun P.𝒜) (S : Set ℝ) :
    s.eval ⁻¹' S ∈ P.𝒜 := by
  classical
  let L : List (Set Ω) := List.ofFn s.set
  have hL : ∀ A ∈ L, A ∈ P.𝒜 := by
    intro A hA
    simp only [L, List.mem_ofFn] at hA
    rcases hA with ⟨i, rfl⟩
    exact s.mem i
  let filt := (atoms L).filter (fun U => decide ((∑ i : Fin s.n, if U ⊆ s.set i then s.val i else 0) ∈ S))
  have hEq : s.eval ⁻¹' S = listUnion filt := by
    ext ω
    rw [Set.mem_preimage, mem_listUnion]
    have hval : ∀ U ∈ atoms L, ω ∈ U →
        (∑ i : Fin s.n, if U ⊆ s.set i then s.val i else 0) = s.eval ω := by
      intro U hU hωU
      simp only [SimpleFun.eval]
      apply Finset.sum_congr rfl
      intro i _
      have hmemL : s.set i ∈ L := by simp only [L, List.mem_ofFn]; exact ⟨i, rfl⟩
      have hiff : U ⊆ s.set i ↔ ω ∈ s.set i := by
        constructor
        · intro hs; exact hs hωU
        · intro hω
          rcases atoms_subset_or_disjoint (s.set i) hmemL U hU with hs | hd
          · exact hs
          · exact False.elim (Set.disjoint_left.mp hd hωU hω)
      by_cases h : ω ∈ s.set i
      · simp [Set.indicator, h, hiff.mpr h]
      · simp [Set.indicator, h, mt hiff.mp h]
    constructor
    · intro hS
      rcases atoms_cover L ω with ⟨U, hU, hωU⟩
      refine ⟨U, List.mem_filter.mpr ⟨hU, decide_eq_true ?_⟩, hωU⟩
      rwa [hval U hU hωU]
    · rintro ⟨U, hU, hωU⟩
      have hU' := List.mem_filter.mp hU
      have hS := of_decide_eq_true hU'.2
      rwa [hval U hU'.1 hωU] at hS
  rw [hEq]
  exact listUnion_mem P fun U hU => atoms_mem P hL U (List.mem_filter.mp hU).1

lemma simple_isMeasurable {Ω : Type*} (P : FinAddProb Ω) (s : SimpleFun P.𝒜) :
    IsMeasurable P.𝒜 s.eval :=
  fun I _ => simple_preimage_mem P s I

lemma simple_isBounded {Ω : Type*} (P : FinAddProb Ω) (s : SimpleFun P.𝒜) :
    IsBounded s.eval := by
  refine ⟨∑ i : Fin s.n, |s.val i|, fun ω => ?_⟩
  simp only [SimpleFun.eval]
  calc
    |∑ i : Fin s.n, (s.set i).indicator (fun _ => s.val i) ω|
        ≤ ∑ i : Fin s.n, |(s.set i).indicator (fun _ => s.val i) ω| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin s.n, |s.val i| := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : ω ∈ s.set i <;> simp [Set.indicator, h]

lemma simple_markov {Ω : Type*} (P : FinAddProb Ω) (s : SimpleFun P.𝒜)
    (hnn : ∀ ω, 0 ≤ s.eval ω) {a : ℝ} (ha : 0 < a) :
    a * P.prob {ω | a ≤ s.eval ω} ≤ s.integral P := by
  have hmem : {ω | a ≤ s.eval ω} ∈ P.𝒜 := simple_preimage_mem P s (Set.Ici a)
  let t := simpleInd P a hmem
  have hle : ∀ ω, t.eval ω ≤ s.eval ω := by
    intro ω
    rw [simpleInd_eval]
    by_cases h : ω ∈ {ω | a ≤ s.eval ω}
    · simp only [Set.indicator, h, ↓reduceIte]; exact h
    · simp only [Set.indicator, h, ↓reduceIte]; exact hnn ω
  have hm := simple_integral_mono P hle
  rwa [simpleInd_integral] at hm

/-! ### Section 3: Uniform step approximation and bddIntegral theory -/

noncomputable def lowerStep {Ω : Type*} (P : FinAddProb Ω) (f : Ω → ℝ)
    (hf : IsMeasurable P.𝒜 f) (a b : ℝ) (N : ℕ) : SimpleFun P.𝒜 where
  n := N + 1
  val := fun i =>
    if i.val < N then a + (i.val : ℝ) * (b - a) / (N : ℝ) else b
  set := fun i =>
    if i.val < N then
      f ⁻¹' Set.Ico (a + (i.val : ℝ) * (b - a) / (N : ℝ))
        (a + ((i.val : ℝ) + 1) * (b - a) / (N : ℝ))
    else
      f ⁻¹' Set.Icc b b
  mem := fun i => by
    by_cases h : i.val < N
    · simp only [h, ↓reduceIte]
      exact hf _ Set.ordConnected_Ico
    · simp only [h, ↓reduceIte]
      exact hf _ Set.ordConnected_Icc

lemma lowerStep_bounds {Ω : Type*} (P : FinAddProb Ω) (f : Ω → ℝ)
    (hf : IsMeasurable P.𝒜 f) {a b : ℝ} {N : ℕ} (hN : 0 < N)
    (hfb : ∀ ω, a ≤ f ω ∧ f ω ≤ b) (ω : Ω) :
    (lowerStep P f hf a b N).eval ω ≤ f ω ∧
      f ω ≤ (lowerStep P f hf a b N).eval ω + (b - a) / (N : ℝ) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hab : a ≤ b := (hfb ω).1.trans (hfb ω).2
  have hstep_nn : 0 ≤ (b - a) / (N : ℝ) := div_nonneg (sub_nonneg.mpr hab) hNr.le
  have hunique : ∀ i j : Fin (N + 1),
      ω ∈ (lowerStep P f hf a b N).set i →
      ω ∈ (lowerStep P f hf a b N).set j → i = j := by
    intro i j hi hj
    by_contra hne
    have hval_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
    have hlt_imp : ∀ u v : Fin (N + 1), u.val < v.val →
        ω ∈ (lowerStep P f hf a b N).set u →
        ω ∈ (lowerStep P f hf a b N).set v → False := by
      intro u v huv hu hv
      have huN : u.val < N := by omega
      simp only [lowerStep, huN, ↓reduceIte, Set.mem_preimage, Set.mem_Ico] at hu
      by_cases hvN : v.val < N
      · simp only [lowerStep, hvN, ↓reduceIte, Set.mem_preimage, Set.mem_Ico] at hv
        have hle1 : (u.val : ℝ) + 1 ≤ (v.val : ℝ) := by exact_mod_cast huv
        have hle2 : a + ((u.val : ℝ) + 1) * (b - a) / (N : ℝ) ≤
            a + (v.val : ℝ) * (b - a) / (N : ℝ) := by
          gcongr
        linarith
      · simp only [lowerStep, hvN, ↓reduceIte, Set.mem_preimage, Set.mem_Icc] at hv
        have hle1 : (u.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast huN
        have hle2 : a + ((u.val : ℝ) + 1) * (b - a) / (N : ℝ) ≤ b := by
          have hcalc : a + (N : ℝ) * (b - a) / (N : ℝ) = b := by
            field_simp [hNr.ne']
            ring
          calc
            a + ((u.val : ℝ) + 1) * (b - a) / (N : ℝ)
                ≤ a + (N : ℝ) * (b - a) / (N : ℝ) := by gcongr
            _ = b := hcalc
        linarith
    rcases lt_or_gt_of_ne hval_ne with h | h
    · exact hlt_imp i j h hi hj
    · exact hlt_imp j i h hj hi
  have hex : ∃ i₀ : Fin (N + 1), ω ∈ (lowerStep P f hf a b N).set i₀ ∧
      (lowerStep P f hf a b N).val i₀ ≤ f ω ∧
      f ω ≤ (lowerStep P f hf a b N).val i₀ + (b - a) / (N : ℝ) := by
    by_cases hEq : f ω = b
    · refine ⟨⟨N, Nat.lt_succ_self N⟩, ?_, ?_, ?_⟩
      · simp [lowerStep, hEq]
      · simp [lowerStep, hEq]
      · simp [lowerStep, hEq]; linarith
    · have hlt : f ω < b := lt_of_le_of_ne (hfb ω).2 hEq
      have hba : 0 < b - a := sub_pos.mpr (lt_of_le_of_lt (hfb ω).1 hlt)
      have hstep : 0 < (b - a) / (N : ℝ) := div_pos hba hNr
      let x : ℝ := (f ω - a) / ((b - a) / (N : ℝ))
      have hx0 : 0 ≤ x := div_nonneg (sub_nonneg.mpr (hfb ω).1) hstep.le
      have hxN : x < (N : ℝ) := by
        rw [div_lt_iff₀ hstep]
        have hcalc : (N : ℝ) * ((b - a) / (N : ℝ)) = b - a := by field_simp [hNr.ne']
        linarith
      let k : ℕ := Nat.floor x
      have hkN : k < N := (Nat.floor_lt hx0).mpr hxN
      have hk1 : (k : ℝ) ≤ x := Nat.floor_le hx0
      have hk2 : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
      have hlo : a + (k : ℝ) * (b - a) / (N : ℝ) ≤ f ω := by
        have hmul := (le_div_iff₀ hstep).mp hk1
        have : (k : ℝ) * ((b - a) / (N : ℝ)) = (k : ℝ) * (b - a) / (N : ℝ) := by ring
        linarith
      have hhi : f ω < a + ((k : ℝ) + 1) * (b - a) / (N : ℝ) := by
        have hmul := (div_lt_iff₀ hstep).mp hk2
        have : ((k : ℝ) + 1) * ((b - a) / (N : ℝ)) = ((k : ℝ) + 1) * (b - a) / (N : ℝ) := by ring
        linarith
      refine ⟨⟨k, Nat.lt_succ_of_lt hkN⟩, ?_, ?_, ?_⟩
      · simp only [lowerStep, hkN, ↓reduceIte, Set.mem_preimage, Set.mem_Ico]
        exact ⟨hlo, hhi⟩
      · simp only [lowerStep, hkN, ↓reduceIte]
        exact hlo
      · simp only [lowerStep, hkN, ↓reduceIte]
        have : a + ((k : ℝ) + 1) * (b - a) / (N : ℝ) =
            a + (k : ℝ) * (b - a) / (N : ℝ) + (b - a) / (N : ℝ) := by ring
        linarith
  rcases hex with ⟨i₀, hi₀, hlo, hhi⟩
  have heval : (lowerStep P f hf a b N).eval ω = (lowerStep P f hf a b N).val i₀ := by
    change ∑ i : Fin (N + 1),
      ((lowerStep P f hf a b N).set i).indicator (fun _ => (lowerStep P f hf a b N).val i) ω =
      (lowerStep P f hf a b N).val i₀
    rw [Finset.sum_eq_single i₀]
    · simp [Set.indicator, hi₀]
    · intro j _ hji
      have hj : ω ∉ (lowerStep P f hf a b N).set j := fun h => hji (hunique j i₀ h hi₀)
      simp [Set.indicator, hj]
    · intro h; exact False.elim (h (Finset.mem_univ i₀))
  rw [heval]
  exact ⟨hlo, hhi⟩

lemma bddLowerSet_nonempty {Ω : Type*} (P : FinAddProb Ω) {f : Ω → ℝ} (hbf : IsBounded f) :
    {r : ℝ | ∃ s : SimpleFun P.𝒜, (∀ ω, s.eval ω ≤ f ω) ∧ r = s.integral P}.Nonempty := by
  rcases hbf with ⟨C, hC⟩
  refine ⟨(simpleConst P (-C)).integral P, simpleConst P (-C), fun ω => ?_, rfl⟩
  rw [simpleConst_eval]
  linarith [(abs_le.mp (hC ω)).1]

lemma bddLowerSet_bddAbove {Ω : Type*} (P : FinAddProb Ω) {f : Ω → ℝ} (hbf : IsBounded f) :
    BddAbove {r : ℝ | ∃ s : SimpleFun P.𝒜, (∀ ω, s.eval ω ≤ f ω) ∧ r = s.integral P} := by
  rcases hbf with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  rintro r ⟨s, hsf, rfl⟩
  have hle : ∀ ω, s.eval ω ≤ (simpleConst P C).eval ω := by
    intro ω
    rw [simpleConst_eval]
    exact (hsf ω).trans (abs_le.mp (hC ω)).2
  simpa [simpleConst_integral] using simple_integral_mono P hle

lemma simple_le_bddIntegral {Ω : Type*} (P : FinAddProb Ω) {f : Ω → ℝ} (hbf : IsBounded f)
    {s : SimpleFun P.𝒜} (hsf : ∀ ω, s.eval ω ≤ f ω) :
    s.integral P ≤ bddIntegral P f :=
  le_csSup (bddLowerSet_bddAbove P hbf) ⟨s, hsf, rfl⟩

lemma bddIntegral_le_simple {Ω : Type*} (P : FinAddProb Ω) {f : Ω → ℝ} (hbf : IsBounded f)
    {s : SimpleFun P.𝒜} (hfs : ∀ ω, f ω ≤ s.eval ω) :
    bddIntegral P f ≤ s.integral P := by
  apply csSup_le (bddLowerSet_nonempty P hbf)
  rintro r ⟨t, htf, rfl⟩
  exact simple_integral_mono P fun ω => (htf ω).trans (hfs ω)

lemma bddIntegral_simple {Ω : Type*} (P : FinAddProb Ω) (s : SimpleFun P.𝒜) :
    bddIntegral P s.eval = s.integral P :=
  le_antisymm
    (bddIntegral_le_simple P (simple_isBounded P s) fun _ => le_rfl)
    (simple_le_bddIntegral P (simple_isBounded P s) fun _ => le_rfl)

lemma bddIntegral_const {Ω : Type*} (P : FinAddProb Ω) (c : ℝ) :
    bddIntegral P (fun _ => c) = c := by
  have heq : (fun _ : Ω => c) = (simpleConst P c).eval := by
    ext ω; rw [simpleConst_eval]
  rw [heq, bddIntegral_simple, simpleConst_integral]

lemma bddIntegral_mono {Ω : Type*} (P : FinAddProb Ω) {f g : Ω → ℝ}
    (hbf : IsBounded f) (hbg : IsBounded g) (hle : ∀ ω, f ω ≤ g ω) :
    bddIntegral P f ≤ bddIntegral P g := by
  apply csSup_le (bddLowerSet_nonempty P hbf)
  rintro r ⟨s, hsf, rfl⟩
  exact simple_le_bddIntegral P hbg fun ω => (hsf ω).trans (hle ω)

lemma bddIntegral_nonneg {Ω : Type*} (P : FinAddProb Ω) {f : Ω → ℝ}
    (hbf : IsBounded f) (hnn : ∀ ω, 0 ≤ f ω) : 0 ≤ bddIntegral P f := by
  rw [← bddIntegral_const P 0]
  exact bddIntegral_mono P ⟨0, fun _ => by simp⟩ hbf hnn

lemma bdd_exists_simple_approx {Ω : Type*} (P : FinAddProb Ω) {f : Ω → ℝ}
    (hf : IsMeasurable P.𝒜 f) (hbf : IsBounded f) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : SimpleFun P.𝒜, ∀ ω, s.eval ω ≤ f ω ∧ f ω ≤ s.eval ω + ε := by
  rcases hbf with ⟨C, hC⟩
  have hCnn : 0 ≤ C := by
    have hne : Nonempty Ω := by
      by_contra h
      rw [not_nonempty_iff] at h
      have h01 : (∅ : Set Ω) = Set.univ := Set.eq_univ_of_forall fun ω => (IsEmpty.false ω).elim
      have h0 := P.prob_empty
      rw [h01, P.prob_univ] at h0
      linarith
    rcases hne with ⟨ω₀⟩
    exact (abs_nonneg _).trans (hC ω₀)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / ε)
  have hNpos : 0 < N := by
    by_contra h
    have h0 : N = 0 := by omega
    subst h0
    have hnn : 0 ≤ 2 * C / ε := div_nonneg (by linarith) hε.le
    simp at hN
    linarith
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  refine ⟨lowerStep P f hf (-C) C N, fun ω => ?_⟩
  have hbounds := lowerStep_bounds P f hf hNpos (fun ω => abs_le.mp (hC ω)) ω
  have hwidth : (C - -C) / (N : ℝ) ≤ ε := by
    rw [div_le_iff₀ hNr]
    have h1 := (div_lt_iff₀ hε).mp hN
    linarith
  exact ⟨hbounds.1, hbounds.2.trans (by linarith)⟩

lemma bddIntegral_add {Ω : Type*} (P : FinAddProb Ω) {f g : Ω → ℝ}
    (hf : IsMeasurable P.𝒜 f) (hg : IsMeasurable P.𝒜 g)
    (hbf : IsBounded f) (hbg : IsBounded g) :
    bddIntegral P (fun ω => f ω + g ω) = bddIntegral P f + bddIntegral P g := by
  have hbfg : IsBounded (fun ω => f ω + g ω) := by
    rcases hbf with ⟨Cf, hCf⟩
    rcases hbg with ⟨Cg, hCg⟩
    exact ⟨Cf + Cg, fun ω => (abs_add_le (f ω) (g ω)).trans (add_le_add (hCf ω) (hCg ω))⟩
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨sf, hsf⟩ := bdd_exists_simple_approx P hf hbf (show 0 < ε / 4 by linarith)
  obtain ⟨sg, hsg⟩ := bdd_exists_simple_approx P hg hbg (show 0 < ε / 4 by linarith)
  have hIf1 : sf.integral P ≤ bddIntegral P f :=
    simple_le_bddIntegral P hbf fun ω => (hsf ω).1
  have hIf2 : bddIntegral P f ≤ sf.integral P + ε / 4 := by
    have h := bddIntegral_le_simple P hbf (s := simpleAdd sf (simpleConst P (ε / 4)))
      (fun ω => by rw [simpleAdd_eval, simpleConst_eval]; exact (hsf ω).2)
    rwa [simpleAdd_integral, simpleConst_integral] at h
  have hIg1 : sg.integral P ≤ bddIntegral P g :=
    simple_le_bddIntegral P hbg fun ω => (hsg ω).1
  have hIg2 : bddIntegral P g ≤ sg.integral P + ε / 4 := by
    have h := bddIntegral_le_simple P hbg (s := simpleAdd sg (simpleConst P (ε / 4)))
      (fun ω => by rw [simpleAdd_eval, simpleConst_eval]; exact (hsg ω).2)
    rwa [simpleAdd_integral, simpleConst_integral] at h
  have hIfg1 : sf.integral P + sg.integral P ≤ bddIntegral P (fun ω => f ω + g ω) := by
    have h := simple_le_bddIntegral P hbfg (s := simpleAdd sf sg)
      (fun ω => by rw [simpleAdd_eval]; exact add_le_add (hsf ω).1 (hsg ω).1)
    rwa [simpleAdd_integral] at h
  have hIfg2 : bddIntegral P (fun ω => f ω + g ω) ≤ sf.integral P + sg.integral P + ε / 2 := by
    have h := bddIntegral_le_simple P hbfg
      (s := simpleAdd (simpleAdd sf sg) (simpleConst P (ε / 2)))
      (fun ω => by
        rw [simpleAdd_eval, simpleAdd_eval, simpleConst_eval]
        linarith [(hsf ω).2, (hsg ω).2])
    rw [simpleAdd_integral, simpleAdd_integral, simpleConst_integral] at h
    exact h
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

lemma bddIntegral_eq_of_identDist_Ici {Ω : Type*} (P : FinAddProb Ω) {f g : Ω → ℝ}
    (hf : IsMeasurable P.𝒜 f) (hg : IsMeasurable P.𝒜 g)
    (hbf : IsBounded f) (hbg : IsBounded g)
    (hid : ∀ t : ℝ, P.prob {ω | t ≤ f ω} = P.prob {ω | t ≤ g ω}) :
    bddIntegral P f = bddIntegral P g := by
  rcases hbf with ⟨Cf, hCf⟩
  rcases hbg with ⟨Cg, hCg⟩
  let C : ℝ := max (max Cf Cg) 1
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCf' : ∀ ω, -C ≤ f ω ∧ f ω ≤ C := fun ω => by
    have h := abs_le.mp (hCf ω)
    have hle : Cf ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    exact ⟨by linarith, by linarith⟩
  have hCg' : ∀ ω, -C ≤ g ω ∧ g ω ≤ C := fun ω => by
    have h := abs_le.mp (hCg ω)
    have hle : Cg ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    exact ⟨by linarith, by linarith⟩
  have hbf' : IsBounded f := ⟨C, fun ω => abs_le.mpr (hCf' ω)⟩
  have hbg' : IsBounded g := ⟨C, fun ω => abs_le.mpr (hCg' ω)⟩
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / (ε / 2))
  have hNpos : 0 < N := by
    by_contra h
    have h0 : N = 0 := by omega
    subst h0
    have hnn : 0 < 2 * C / (ε / 2) := div_pos (by linarith) (by linarith)
    simp at hN
    linarith
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  let sf := lowerStep P f hf (-C) C N
  let sg := lowerStep P g hg (-C) C N
  have hstep_eq : sf.integral P = sg.integral P := by
    simp only [SimpleFun.integral, sf, sg, lowerStep]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val < N
    · simp only [hi, ↓reduceIte]
      congr 1
      let a₁ := -C + (i.val : ℝ) * (C - -C) / (N : ℝ)
      let a₂ := -C + ((i.val : ℝ) + 1) * (C - -C) / (N : ℝ)
      have ha : a₁ ≤ a₂ := by
        show -C + (i.val : ℝ) * (C - -C) / (N : ℝ) ≤ -C + ((i.val : ℝ) + 1) * (C - -C) / (N : ℝ)
        have hpos : 0 ≤ (C - -C) / (N : ℝ) := div_nonneg (by linarith) hNr.le
        have : -C + ((i.val : ℝ) + 1) * (C - -C) / (N : ℝ) =
            -C + (i.val : ℝ) * (C - -C) / (N : ℝ) + (C - -C) / (N : ℝ) := by ring
        linarith
      have hsf_eq : f ⁻¹' Set.Ico a₁ a₂ = {ω | a₁ ≤ f ω} \ {ω | a₂ ≤ f ω} := by
        ext ω; simp [Set.Ico, not_le]
      have hsg_eq : g ⁻¹' Set.Ico a₁ a₂ = {ω | a₁ ≤ g ω} \ {ω | a₂ ≤ g ω} := by
        ext ω; simp [Set.Ico, not_le]
      have hf1 : {ω | a₁ ≤ f ω} ∈ P.𝒜 := hf (Set.Ici a₁) Set.ordConnected_Ici
      have hf2 : {ω | a₂ ≤ f ω} ∈ P.𝒜 := hf (Set.Ici a₂) Set.ordConnected_Ici
      have hg1 : {ω | a₁ ≤ g ω} ∈ P.𝒜 := hg (Set.Ici a₁) Set.ordConnected_Ici
      have hg2 : {ω | a₂ ≤ g ω} ∈ P.𝒜 := hg (Set.Ici a₂) Set.ordConnected_Ici
      rw [hsf_eq, hsg_eq]
      rw [prob_diff P hf1 hf2 (fun ω h => ha.trans h),
          prob_diff P hg1 hg2 (fun ω h => ha.trans h),
          hid a₁, hid a₂]
    · simp only [hi, ↓reduceIte]
      congr 1
      have hsf_eq : f ⁻¹' Set.Icc C C = {ω | C ≤ f ω} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Icc, Set.mem_setOf_eq]
        exact ⟨fun h => h.1, fun h => ⟨h, (hCf' ω).2⟩⟩
      have hsg_eq : g ⁻¹' Set.Icc C C = {ω | C ≤ g ω} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Icc, Set.mem_setOf_eq]
        exact ⟨fun h => h.1, fun h => ⟨h, (hCg' ω).2⟩⟩
      rw [hsf_eq, hsg_eq, hid C]
  have hwf : (C - -C) / (N : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ hNr]
    have h1 := (div_lt_iff₀ (show 0 < ε / 2 by linarith)).mp hN
    linarith
  have hbf1 : sf.integral P ≤ bddIntegral P f :=
    simple_le_bddIntegral P hbf' fun ω => (lowerStep_bounds P f hf hNpos hCf' ω).1
  have hbf2 : bddIntegral P f ≤ sf.integral P + ε / 2 := by
    have h := bddIntegral_le_simple P hbf' (s := simpleAdd sf (simpleConst P (ε / 2)))
      (fun ω => by
        rw [simpleAdd_eval, simpleConst_eval]
        linarith [(lowerStep_bounds P f hf hNpos hCf' ω).2])
    rwa [simpleAdd_integral, simpleConst_integral] at h
  have hbg1 : sg.integral P ≤ bddIntegral P g :=
    simple_le_bddIntegral P hbg' fun ω => (lowerStep_bounds P g hg hNpos hCg' ω).1
  have hbg2 : bddIntegral P g ≤ sg.integral P + ε / 2 := by
    have h := bddIntegral_le_simple P hbg' (s := simpleAdd sg (simpleConst P (ε / 2)))
      (fun ω => by
        rw [simpleAdd_eval, simpleConst_eval]
        linarith [(lowerStep_bounds P g hg hNpos hCg' ω).2])
    rwa [simpleAdd_integral, simpleConst_integral] at h
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

/-! ### Section 4: Measurability closure properties -/

lemma isMeasurable_of_Ici_Ioi {Ω : Type*} (P : FinAddProb Ω) {f : Ω → ℝ}
    (h : ∀ a : ℝ, f ⁻¹' Set.Ici a ∈ P.𝒜 ∧ f ⁻¹' Set.Ioi a ∈ P.𝒜) :
    IsMeasurable P.𝒜 f := by
  classical
  intro I hI
  by_cases hne : I.Nonempty
  · let L : Set ℝ :=
      if BddBelow I then (if sInf I ∈ I then Set.Ici (sInf I) else Set.Ioi (sInf I)) else Set.univ
    let U : Set ℝ :=
      if BddAbove I then (if sSup I ∈ I then Set.Iic (sSup I) else Set.Iio (sSup I)) else Set.univ
    have hL : f ⁻¹' L ∈ P.𝒜 := by
      simp only [L]
      split_ifs
      · exact (h (sInf I)).1
      · exact (h (sInf I)).2
      · exact univ_mem P
    have hU : f ⁻¹' U ∈ P.𝒜 := by
      simp only [U]
      split_ifs
      · have hEq : f ⁻¹' Set.Iic (sSup I) = (f ⁻¹' Set.Ioi (sSup I))ᶜ := by
          ext ω; simp [not_lt]
        rw [hEq]
        exact P.compl_mem (h (sSup I)).2
      · have hEq : f ⁻¹' Set.Iio (sSup I) = (f ⁻¹' Set.Ici (sSup I))ᶜ := by
          ext ω; simp [not_le]
        rw [hEq]
        exact P.compl_mem (h (sSup I)).1
      · exact univ_mem P
    have hEq : I = L ∩ U := by
      ext x
      constructor
      · intro hx
        constructor
        · simp only [L]
          split_ifs with hbb hmem
          · exact csInf_le hbb hx
          · exact lt_of_le_of_ne (csInf_le hbb hx) (fun heq => hmem (heq ▸ hx))
          · trivial
        · simp only [U]
          split_ifs with hba hmem
          · exact le_csSup hba hx
          · exact lt_of_le_of_ne (le_csSup hba hx) (fun heq => hmem (heq.symm ▸ hx))
          · trivial
      · rintro ⟨hxL, hxU⟩
        have hlow : ∃ u ∈ I, u ≤ x := by
          simp only [L] at hxL
          split_ifs at hxL with hbb hmem
          · exact ⟨sInf I, hmem, hxL⟩
          · obtain ⟨u, huI, hux⟩ := exists_lt_of_csInf_lt hne hxL
            exact ⟨u, huI, hux.le⟩
          · rw [not_bddBelow_iff] at hbb
            obtain ⟨u, huI, hux⟩ := hbb x
            exact ⟨u, huI, hux.le⟩
        have hhigh : ∃ v ∈ I, x ≤ v := by
          simp only [U] at hxU
          split_ifs at hxU with hba hmem
          · exact ⟨sSup I, hmem, hxU⟩
          · obtain ⟨v, hvI, hxv⟩ := exists_lt_of_lt_csSup hne hxU
            exact ⟨v, hvI, hxv.le⟩
          · rw [not_bddAbove_iff] at hba
            obtain ⟨v, hvI, hxv⟩ := hba x
            exact ⟨v, hvI, hxv.le⟩
        rcases hlow with ⟨u, huI, hux⟩
        rcases hhigh with ⟨v, hvI, hxv⟩
        exact hI.out huI hvI ⟨hux, hxv⟩
    rw [hEq, Set.preimage_inter]
    exact inter_mem P hL hU
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Set.preimage_empty]
    exact P.empty_mem

lemma isMeasurable_const {Ω : Type*} (P : FinAddProb Ω) (c : ℝ) :
    IsMeasurable P.𝒜 (fun _ => c) := by
  intro I _
  by_cases h : c ∈ I
  · have : (fun _ : Ω => c) ⁻¹' I = Set.univ := by ext _; simp [h]
    rw [this]; exact univ_mem P
  · have : (fun _ : Ω => c) ⁻¹' I = ∅ := by ext _; simp [h]
    rw [this]; exact P.empty_mem

lemma isMeasurable_neg {Ω : Type*} (P : FinAddProb Ω) {f : Ω → ℝ}
    (hf : IsMeasurable P.𝒜 f) : IsMeasurable P.𝒜 (fun ω => -f ω) := by
  apply isMeasurable_of_Ici_Ioi P
  intro a
  constructor
  · have hEq : (fun ω => -f ω) ⁻¹' Set.Ici a = f ⁻¹' Set.Iic (-a) := by
      ext ω; simp [le_neg]
    rw [hEq]; exact hf _ Set.ordConnected_Iic
  · have hEq : (fun ω => -f ω) ⁻¹' Set.Ioi a = f ⁻¹' Set.Iio (-a) := by
      ext ω; simp [lt_neg]
    rw [hEq]; exact hf _ Set.ordConnected_Iio

lemma isMeasurable_abs {Ω : Type*} (P : FinAddProb Ω) {f : Ω → ℝ}
    (hf : IsMeasurable P.𝒜 f) : IsMeasurable P.𝒜 (fun ω => |f ω|) := by
  apply isMeasurable_of_Ici_Ioi P
  intro a
  constructor
  · have hEq : (fun ω => |f ω|) ⁻¹' Set.Ici a = f ⁻¹' Set.Ici a ∪ f ⁻¹' Set.Iic (-a) := by
      ext ω; simp [le_abs, le_neg]
    rw [hEq]
    exact P.union_mem (hf _ Set.ordConnected_Ici) (hf _ Set.ordConnected_Iic)
  · have hEq : (fun ω => |f ω|) ⁻¹' Set.Ioi a = f ⁻¹' Set.Ioi a ∪ f ⁻¹' Set.Iio (-a) := by
      ext ω; simp [lt_abs, lt_neg]
    rw [hEq]
    exact P.union_mem (hf _ Set.ordConnected_Ioi) (hf _ Set.ordConnected_Iio)

lemma isMeasurable_posPart {Ω : Type*} (P : FinAddProb Ω) {f : Ω → ℝ}
    (hf : IsMeasurable P.𝒜 f) : IsMeasurable P.𝒜 (fun ω => max (f ω) 0) := by
  apply isMeasurable_of_Ici_Ioi P
  intro a
  constructor
  · by_cases ha : a ≤ 0
    · have hEq : (fun ω => max (f ω) 0) ⁻¹' Set.Ici a = Set.univ := by
        ext ω; simp [le_max_iff, ha]
      rw [hEq]; exact univ_mem P
    · have hEq : (fun ω => max (f ω) 0) ⁻¹' Set.Ici a = f ⁻¹' Set.Ici a := by
        ext ω; simp [le_max_iff, ha]
      rw [hEq]; exact hf _ Set.ordConnected_Ici
  · by_cases ha : a < 0
    · have hEq : (fun ω => max (f ω) 0) ⁻¹' Set.Ioi a = Set.univ := by
        ext ω; simp [lt_max_iff, ha]
      rw [hEq]; exact univ_mem P
    · have hEq : (fun ω => max (f ω) 0) ⁻¹' Set.Ioi a = f ⁻¹' Set.Ioi a := by
        ext ω; simp [lt_max_iff, ha]
      rw [hEq]; exact hf _ Set.ordConnected_Ioi

lemma isMeasurable_min_const {Ω : Type*} (P : FinAddProb Ω) {f : Ω → ℝ}
    (hf : IsMeasurable P.𝒜 f) (C : ℝ) : IsMeasurable P.𝒜 (fun ω => min (f ω) C) := by
  apply isMeasurable_of_Ici_Ioi P
  intro a
  constructor
  · by_cases ha : a ≤ C
    · have hEq : (fun ω => min (f ω) C) ⁻¹' Set.Ici a = f ⁻¹' Set.Ici a := by
        ext ω; simp [le_min_iff, ha]
      rw [hEq]; exact hf _ Set.ordConnected_Ici
    · have hEq : (fun ω => min (f ω) C) ⁻¹' Set.Ici a = ∅ := by
        ext ω; simp [le_min_iff, ha]
      rw [hEq]; exact P.empty_mem
  · by_cases ha : a < C
    · have hEq : (fun ω => min (f ω) C) ⁻¹' Set.Ioi a = f ⁻¹' Set.Ioi a := by
        ext ω; simp [lt_min_iff, ha]
      rw [hEq]; exact hf _ Set.ordConnected_Ioi
    · have hEq : (fun ω => min (f ω) C) ⁻¹' Set.Ioi a = ∅ := by
        ext ω; simp [lt_min_iff, ha]
      rw [hEq]; exact P.empty_mem

lemma isMeasurable_piecewise {Ω : Type*} (P : FinAddProb Ω) {A : Set Ω} (hA : A ∈ P.𝒜)
    {f g : Ω → ℝ} (hf : IsMeasurable P.𝒜 f) (hg : IsMeasurable P.𝒜 g) :
    letI := Classical.propDecidable
    IsMeasurable P.𝒜 (fun ω => if ω ∈ A then f ω else g ω) := by
  classical
  intro I hI
  have hEq : (fun ω => if ω ∈ A then f ω else g ω) ⁻¹' I =
      (A ∩ f ⁻¹' I) ∪ (Aᶜ ∩ g ⁻¹' I) := by
    ext ω
    by_cases h : ω ∈ A <;> simp [h]
  rw [hEq]
  exact P.union_mem (inter_mem P hA (hf I hI)) (inter_mem P (P.compl_mem hA) (hg I hI))

/-! ### Section 5: Nonnegative integral, tail decay, and distribution invariance -/

lemma nnLowerSet_nonempty {Ω : Type*} (P : FinAddProb Ω) {f : Ω → ℝ}
    (hnn : ∀ ω, 0 ≤ f ω) : (nnLowerSet P f).Nonempty := by
  refine ⟨0, fun _ => 0, isMeasurable_const P 0, ⟨0, fun _ => by simp⟩,
    fun ω => ⟨le_rfl, hnn ω⟩, (bddIntegral_const P 0).symm⟩

lemma bddIntegral_le_nnIntegral {Ω : Type*} (P : FinAddProb Ω) {f g : Ω → ℝ}
    (hg : IsMeasurable P.𝒜 g) (hbg : IsBounded g)
    (hbounds : ∀ ω, 0 ≤ g ω ∧ g ω ≤ f ω) (hbdd : BddAbove (nnLowerSet P f)) :
    bddIntegral P g ≤ nnIntegral P f :=
  le_csSup hbdd ⟨g, hg, hbg, hbounds, rfl⟩

lemma nnIntegral_nonneg {Ω : Type*} (P : FinAddProb Ω) {f : Ω → ℝ}
    (hnn : ∀ ω, 0 ≤ f ω) (hbdd : BddAbove (nnLowerSet P f)) :
    0 ≤ nnIntegral P f := by
  have h0 : (0 : ℝ) ∈ nnLowerSet P f :=
    ⟨fun _ => 0, isMeasurable_const P 0, ⟨0, fun _ => by simp⟩,
      fun ω => ⟨le_rfl, hnn ω⟩, (bddIntegral_const P 0).symm⟩
  exact le_csSup hbdd h0

lemma nnLowerSet_bddAbove_of_le {Ω : Type*} (P : FinAddProb Ω) {f₁ f₂ : Ω → ℝ}
    (hle : ∀ ω, f₁ ω ≤ f₂ ω) (hbdd : BddAbove (nnLowerSet P f₂)) :
    BddAbove (nnLowerSet P f₁) := by
  rcases hbdd with ⟨B, hB⟩
  refine ⟨B, ?_⟩
  rintro r ⟨g, hg, hbg, hbounds, rfl⟩
  exact hB ⟨g, hg, hbg, fun ω => ⟨(hbounds ω).1, (hbounds ω).2.trans (hle ω)⟩, rfl⟩

lemma nnIntegral_mono {Ω : Type*} (P : FinAddProb Ω) {f₁ f₂ : Ω → ℝ}
    (hnn : ∀ ω, 0 ≤ f₁ ω) (hle : ∀ ω, f₁ ω ≤ f₂ ω)
    (hbdd : BddAbove (nnLowerSet P f₂)) :
    nnIntegral P f₁ ≤ nnIntegral P f₂ := by
  apply csSup_le (nnLowerSet_nonempty P hnn)
  rintro r ⟨g, hg, hbg, hbounds, rfl⟩
  exact bddIntegral_le_nnIntegral P hg hbg
    (fun ω => ⟨(hbounds ω).1, (hbounds ω).2.trans (hle ω)⟩) hbdd

lemma nnIntegral_bdd {Ω : Type*} (P : FinAddProb Ω) {f : Ω → ℝ}
    (hf : IsMeasurable P.𝒜 f) (hbf : IsBounded f) (hnn : ∀ ω, 0 ≤ f ω) :
    nnIntegral P f = bddIntegral P f := by
  have hbdd : BddAbove (nnLowerSet P f) := by
    refine ⟨bddIntegral P f, ?_⟩
    rintro r ⟨g, _, hbg, hbounds, rfl⟩
    exact bddIntegral_mono P hbg hbf fun ω => (hbounds ω).2
  apply le_antisymm
  · apply csSup_le (nnLowerSet_nonempty P hnn)
    rintro r ⟨g, _, hbg, hbounds, rfl⟩
    exact bddIntegral_mono P hbg hbf fun ω => (hbounds ω).2
  · exact bddIntegral_le_nnIntegral P hf hbf (fun ω => ⟨hnn ω, le_rfl⟩) hbdd

lemma nnIntegral_tail_small {Ω : Type*} (P : FinAddProb Ω) {X : Ω → ℝ}
    (hint : IsIntegrable P X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧
      nnIntegral P (fun ω => |if |X ω| ≤ M then 0 else X ω|) ≤ 2 * δ := by
  classical
  have hX : IsMeasurable P.𝒜 X := hint.1
  have habsX : IsMeasurable P.𝒜 (fun ω => |X ω|) := isMeasurable_abs P hX
  have hbdd : BddAbove (nnLowerSet P (fun ω => |X ω|)) := hint.2
  have hne : (nnLowerSet P (fun ω => |X ω|)).Nonempty :=
    nnLowerSet_nonempty P fun ω => abs_nonneg _
  set L : ℝ := nnIntegral P (fun ω => |X ω|)
  have hLnn : 0 ≤ L := nnIntegral_nonneg P (fun ω => abs_nonneg _) hbdd
  obtain ⟨r, hr, hLr⟩ := exists_lt_of_lt_csSup hne (show L - δ < L by linarith)
  rcases hr with ⟨g, hg, hbg, hg_bounds, rfl⟩
  rcases hbg with ⟨K₀, hK₀⟩
  let K : ℝ := max K₀ 0
  have hKnn : 0 ≤ K := le_max_right _ _
  have hgK : ∀ ω, |g ω| ≤ K := fun ω => (hK₀ ω).trans (le_max_left _ _)
  let M : ℝ := max 1 (K * L / δ + 1)
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMge : K * L / δ < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine ⟨M, hMpos, ?_⟩
  let A : Set Ω := {ω | |X ω| ≤ M}
  have hA : A ∈ P.𝒜 := habsX (Set.Iic M) Set.ordConnected_Iic
  have hAc : Aᶜ ∈ P.𝒜 := P.compl_mem hA
  have htail_prob : M * P.prob Aᶜ ≤ L := by
    let m : SimpleFun P.𝒜 := simpleInd P M hAc
    have hm_le : ∀ ω, 0 ≤ m.eval ω ∧ m.eval ω ≤ |X ω| := by
      intro ω
      rw [simpleInd_eval]
      by_cases h : ω ∈ Aᶜ
      · have hgt : M < |X ω| := by simpa [A] using h
        simp only [Set.indicator, h, ↓reduceIte]
        exact ⟨hMpos.le, hgt.le⟩
      · simp [Set.indicator, h, abs_nonneg]
    have h1 : bddIntegral P m.eval ≤ L :=
      bddIntegral_le_nnIntegral P (simple_isMeasurable P m) (simple_isBounded P m) hm_le hbdd
    rwa [bddIntegral_simple, simpleInd_integral] at h1
  let g₁ : Ω → ℝ := fun ω => if ω ∈ A then g ω else 0
  let g₂ : Ω → ℝ := fun ω => if ω ∈ A then 0 else g ω
  have hg₁m : IsMeasurable P.𝒜 g₁ := isMeasurable_piecewise P hA hg (isMeasurable_const P 0)
  have hg₂m : IsMeasurable P.𝒜 g₂ := isMeasurable_piecewise P hA (isMeasurable_const P 0) hg
  have hbg₁ : IsBounded g₁ := ⟨K, fun ω => by
    show |if ω ∈ A then g ω else 0| ≤ K
    split_ifs <;> simp [hgK ω, hKnn]⟩
  have hbg₂ : IsBounded g₂ := ⟨K, fun ω => by
    show |if ω ∈ A then 0 else g ω| ≤ K
    split_ifs <;> simp [hgK ω, hKnn]⟩
  have hg_split : g = fun ω => g₁ ω + g₂ ω := by
    ext ω; dsimp [g₁, g₂]; split_ifs <;> ring
  have hg_int : bddIntegral P g = bddIntegral P g₁ + bddIntegral P g₂ := by
    conv_lhs => rw [hg_split]
    exact bddIntegral_add P hg₁m hg₂m hbg₁ hbg₂
  have hg₂_le : bddIntegral P g₂ ≤ K * P.prob Aᶜ := by
    let kInd := simpleInd P K hAc
    have hle : ∀ ω, g₂ ω ≤ kInd.eval ω := by
      intro ω
      rw [simpleInd_eval]
      dsimp [g₂]
      by_cases h : ω ∈ A
      · have hc : ω ∉ Aᶜ := by simp [h]
        simp [Set.indicator, h, hc]
      · have hc : ω ∈ Aᶜ := h
        simp only [h, ↓reduceIte, Set.indicator, hc]
        exact (abs_le.mp (hgK ω)).2
    have h1 := bddIntegral_le_simple P hbg₂ hle
    rwa [simpleInd_integral] at h1
  apply csSup_le (nnLowerSet_nonempty P fun ω => abs_nonneg _)
  rintro r' ⟨h, hh, hbh, hh_bounds, rfl⟩
  let f₁ : Ω → ℝ := fun ω => if ω ∈ A then g ω else h ω
  have hf₁m : IsMeasurable P.𝒜 f₁ := isMeasurable_piecewise P hA hg hh
  have hbf₁ : IsBounded f₁ := by
    rcases hbh with ⟨Ch, hCh⟩
    refine ⟨max K Ch, fun ω => ?_⟩
    dsimp [f₁]
    split_ifs
    · exact (hgK ω).trans (le_max_left _ _)
    · exact (hCh ω).trans (le_max_right _ _)
  have hf₁_bounds : ∀ ω, 0 ≤ f₁ ω ∧ f₁ ω ≤ |X ω| := by
    intro ω
    dsimp [f₁]
    by_cases hω : ω ∈ A
    · simp only [hω, ↓reduceIte]
      exact hg_bounds ω
    · simp only [hω, ↓reduceIte]
      have hnot : ¬(|X ω| ≤ M) := hω
      have hb := hh_bounds ω
      simp only [hnot, ↓reduceIte] at hb
      exact hb
  have hf₁_eq : f₁ = fun ω => g₁ ω + h ω := by
    ext ω
    dsimp [f₁, g₁]
    by_cases hω : ω ∈ A
    · have hle0 : h ω ≤ 0 := by
        have hb := (hh_bounds ω).2
        have hleM : |X ω| ≤ M := hω
        simpa [hleM] using hb
      have hh0 : h ω = 0 := le_antisymm hle0 (hh_bounds ω).1
      simp [hω, hh0]
    · simp [hω]
  have hf₁_int : bddIntegral P f₁ = bddIntegral P g₁ + bddIntegral P h := by
    conv_lhs => rw [hf₁_eq]
    exact bddIntegral_add P hg₁m hh hbg₁ hbh
  have hf₁_leL : bddIntegral P f₁ ≤ L :=
    bddIntegral_le_nnIntegral P hf₁m hbf₁ hf₁_bounds hbdd
  have hKL_bound : K * P.prob Aᶜ ≤ δ := by
    have hprob_le : P.prob Aᶜ ≤ L / M := (le_div_iff₀ hMpos).mpr (by linarith)
    have hmul : K * P.prob Aᶜ ≤ K * (L / M) := mul_le_mul_of_nonneg_left hprob_le hKnn
    have h2 : K * (L / M) ≤ δ := by
      have hcalc : K * (L / M) = K * L / M := by ring
      rw [hcalc, div_le_iff₀ hMpos]
      have h3 := (div_lt_iff₀ hδ).mp hMge
      linarith
    exact hmul.trans h2
  linarith

open Classical in
lemma nnIntegral_split_trunc {Ω : Type*} (P : FinAddProb Ω) {f : Ω → ℝ}
    (hf : IsMeasurable P.𝒜 f) (hnn : ∀ ω, 0 ≤ f ω)
    (hbdd : BddAbove (nnLowerSet P f)) {A : Set Ω} (hA : A ∈ P.𝒜)
    (hbA : IsBounded (fun ω => if ω ∈ A then f ω else 0)) :
    nnIntegral P f =
      bddIntegral P (fun ω => if ω ∈ A then f ω else 0) +
      nnIntegral P (fun ω => if ω ∈ A then 0 else f ω) := by
  classical
  let f₁ : Ω → ℝ := fun ω => if ω ∈ A then f ω else 0
  let f₂ : Ω → ℝ := fun ω => if ω ∈ A then 0 else f ω
  have hf₁m : IsMeasurable P.𝒜 f₁ := isMeasurable_piecewise P hA hf (isMeasurable_const P 0)
  have hf₂_le : ∀ ω, f₂ ω ≤ f ω := fun ω => by
    dsimp [f₂]; split_ifs <;> [exact hnn ω; exact le_rfl]
  have hf₂_nn : ∀ ω, 0 ≤ f₂ ω := fun ω => by
    dsimp [f₂]; split_ifs <;> [exact le_rfl; exact hnn ω]
  have hbdd₂ : BddAbove (nnLowerSet P f₂) := nnLowerSet_bddAbove_of_le P hf₂_le hbdd
  apply le_antisymm
  · apply csSup_le (nnLowerSet_nonempty P hnn)
    rintro r ⟨g, hg, hbg, hg_bounds, rfl⟩
    let g₁ : Ω → ℝ := fun ω => if ω ∈ A then g ω else 0
    let g₂ : Ω → ℝ := fun ω => if ω ∈ A then 0 else g ω
    have hg₁m : IsMeasurable P.𝒜 g₁ := isMeasurable_piecewise P hA hg (isMeasurable_const P 0)
    have hg₂m : IsMeasurable P.𝒜 g₂ := isMeasurable_piecewise P hA (isMeasurable_const P 0) hg
    rcases hbg with ⟨Cg, hCg⟩
    have hCgnn : 0 ≤ max Cg 0 := le_max_right _ _
    have hbg₁ : IsBounded g₁ := ⟨max Cg 0, fun ω => by
      dsimp [g₁]; split_ifs
      · exact (hCg ω).trans (le_max_left _ _)
      · simpa using hCgnn⟩
    have hbg₂ : IsBounded g₂ := ⟨max Cg 0, fun ω => by
      dsimp [g₂]; split_ifs
      · simpa using hCgnn
      · exact (hCg ω).trans (le_max_left _ _)⟩
    have hg_eq : g = fun ω => g₁ ω + g₂ ω := by
      ext ω; dsimp [g₁, g₂]; split_ifs <;> ring
    have hg_int : bddIntegral P g = bddIntegral P g₁ + bddIntegral P g₂ := by
      conv_lhs => rw [hg_eq]
      exact bddIntegral_add P hg₁m hg₂m hbg₁ hbg₂
    have h1 : bddIntegral P g₁ ≤ bddIntegral P f₁ :=
      bddIntegral_mono P hbg₁ hbA fun ω => by
        dsimp [g₁, f₁]; split_ifs <;> [exact (hg_bounds ω).2; exact le_rfl]
    have h2 : bddIntegral P g₂ ≤ nnIntegral P f₂ :=
      bddIntegral_le_nnIntegral P hg₂m hbg₂
        (fun ω => by
          dsimp [g₂, f₂]; split_ifs
          · exact ⟨le_rfl, le_rfl⟩
          · exact hg_bounds ω)
        hbdd₂
    linarith
  · have hstep : ∀ r ∈ nnLowerSet P f₂, bddIntegral P f₁ + r ≤ nnIntegral P f := by
      rintro r ⟨h, hh, hbh, hh_bounds, rfl⟩
      let u : Ω → ℝ := fun ω => f₁ ω + h ω
      have hu_eq : u = fun ω => if ω ∈ A then f ω else h ω := by
        ext ω
        dsimp [u, f₁]
        by_cases hω : ω ∈ A
        · have hle0 : h ω ≤ 0 := by simpa [f₂, hω] using (hh_bounds ω).2
          have hh0 : h ω = 0 := le_antisymm hle0 (hh_bounds ω).1
          simp [hω, hh0]
        · simp [hω]
      have hum : IsMeasurable P.𝒜 u := by
        rw [hu_eq]
        exact isMeasurable_piecewise P hA hf hh
      have hbu : IsBounded u := by
        rcases hbA with ⟨C1, hC1⟩
        rcases hbh with ⟨C2, hC2⟩
        exact ⟨C1 + C2, fun ω => (abs_add_le _ _).trans (add_le_add (hC1 ω) (hC2 ω))⟩
      have hu_bounds : ∀ ω, 0 ≤ u ω ∧ u ω ≤ f ω := by
        intro ω
        rw [congrFun hu_eq ω]
        by_cases hω : ω ∈ A
        · simp only [hω, ↓reduceIte]; exact ⟨hnn ω, le_rfl⟩
        · simp only [hω, ↓reduceIte]
          simpa [f₂, hω] using hh_bounds ω
      have hadd := bddIntegral_add P hf₁m hh hbA hbh
      rw [← hadd]
      exact bddIntegral_le_nnIntegral P hum hbu hu_bounds hbdd
    have hsub : nnIntegral P f₂ ≤ nnIntegral P f - bddIntegral P f₁ := by
      apply csSup_le (nnLowerSet_nonempty P hf₂_nn)
      intro r hr
      linarith [hstep r hr]
    linarith

lemma faIntegral_sub_bddIntegral_Y_le {Ω : Type*} (P : FinAddProb Ω) {X : Ω → ℝ}
    (hint : IsIntegrable P X) {M : ℝ} (hM : 0 < M) :
    |faIntegral P X - bddIntegral P (fun ω => if |X ω| ≤ M then X ω else 0)| ≤
      nnIntegral P (fun ω => |if |X ω| ≤ M then 0 else X ω|) := by
  classical
  have hX := hint.1
  have habsX := isMeasurable_abs P hX
  let A : Set Ω := {ω | |X ω| ≤ M}
  have hA : A ∈ P.𝒜 := habsX (Set.Iic M) Set.ordConnected_Iic
  let Xp : Ω → ℝ := fun ω => max (X ω) 0
  let Xm : Ω → ℝ := fun ω => max (-X ω) 0
  let Y : Ω → ℝ := fun ω => if |X ω| ≤ M then X ω else 0
  let Yp : Ω → ℝ := fun ω => if ω ∈ A then Xp ω else 0
  let Ym : Ω → ℝ := fun ω => if ω ∈ A then Xm ω else 0
  let Zp : Ω → ℝ := fun ω => if ω ∈ A then 0 else Xp ω
  let Zm : Ω → ℝ := fun ω => if ω ∈ A then 0 else Xm ω
  let absZ : Ω → ℝ := fun ω => |if |X ω| ≤ M then 0 else X ω|
  have hXpm : IsMeasurable P.𝒜 Xp := isMeasurable_posPart P hX
  have hXmm : IsMeasurable P.𝒜 Xm := isMeasurable_posPart P (isMeasurable_neg P hX)
  have hbdd_abs : BddAbove (nnLowerSet P (fun ω => |X ω|)) := hint.2
  have hbdd_Xp : BddAbove (nnLowerSet P Xp) :=
    nnLowerSet_bddAbove_of_le P (fun ω => max_le (le_abs_self _) (abs_nonneg _)) hbdd_abs
  have hbdd_Xm : BddAbove (nnLowerSet P Xm) :=
    nnLowerSet_bddAbove_of_le P (fun ω => max_le (neg_le_abs _) (abs_nonneg _)) hbdd_abs
  have hbdd_absZ : BddAbove (nnLowerSet P absZ) :=
    nnLowerSet_bddAbove_of_le P (fun ω => by
      dsimp [absZ]; split_ifs <;> simp [abs_nonneg]) hbdd_abs
  have hbYp : IsBounded Yp := ⟨M, fun ω => by
    dsimp [Yp, Xp, A]
    split_ifs with h
    · rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((abs_le.mp h).2) hM.le
    · simp [hM.le]⟩
  have hbYm : IsBounded Ym := ⟨M, fun ω => by
    dsimp [Ym, Xm, A]
    split_ifs with h
    · rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [(abs_le.mp h).1]) hM.le
    · simp [hM.le]⟩
  have hsplit_p := nnIntegral_split_trunc P hXpm (fun ω => le_max_right _ _) hbdd_Xp hA hbYp
  have hsplit_m := nnIntegral_split_trunc P hXmm (fun ω => le_max_right _ _) hbdd_Xm hA hbYm
  have hYp_eq : Yp = fun ω => Y ω + Ym ω := by
    ext ω
    dsimp [Y, Yp, Ym, Xp, Xm, A]
    split_ifs with h
    · by_cases hx : 0 ≤ X ω
      · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
      · rw [max_eq_right (le_of_not_ge hx), max_eq_left (by linarith)]; ring
    · ring
  have hYm_meas : IsMeasurable P.𝒜 Ym := isMeasurable_piecewise P hA hXmm (isMeasurable_const P 0)
  have hY_meas : IsMeasurable P.𝒜 Y := isMeasurable_piecewise P hA hX (isMeasurable_const P 0)
  have hbY : IsBounded Y := ⟨M, fun ω => by
    dsimp [Y]; split_ifs with h
    · exact h
    · simp [hM.le]⟩
  have hY_int : bddIntegral P Yp = bddIntegral P Y + bddIntegral P Ym := by
    conv_lhs => rw [hYp_eq]
    exact bddIntegral_add P hY_meas hYm_meas hbY hbYm
  have hdiff : faIntegral P X - bddIntegral P Y = nnIntegral P Zp - nnIntegral P Zm := by
    dsimp [faIntegral]
    change nnIntegral P Xp - nnIntegral P Xm - bddIntegral P Y =
      nnIntegral P Zp - nnIntegral P Zm
    linarith
  have hZp_le : nnIntegral P Zp ≤ nnIntegral P absZ :=
    nnIntegral_mono P (fun ω => by dsimp [Zp, Xp]; split_ifs <;> [exact le_rfl; exact le_max_right _ _])
      (fun ω => by
        dsimp [Zp, Xp, absZ, A]
        split_ifs <;> [exact abs_nonneg _; exact max_le (le_abs_self _) (abs_nonneg _)])
      hbdd_absZ
  have hZm_le : nnIntegral P Zm ≤ nnIntegral P absZ :=
    nnIntegral_mono P (fun ω => by dsimp [Zm, Xm]; split_ifs <;> [exact le_rfl; exact le_max_right _ _])
      (fun ω => by
        dsimp [Zm, Xm, absZ, A]
        split_ifs <;> [exact abs_nonneg _; exact max_le (neg_le_abs _) (abs_nonneg _)])
      hbdd_absZ
  have hZp_nn : 0 ≤ nnIntegral P Zp :=
    nnIntegral_nonneg P
      (fun ω => by dsimp [Zp, Xp]; split_ifs <;> [exact le_rfl; exact le_max_right _ _])
      (nnLowerSet_bddAbove_of_le P (fun ω => by
        dsimp [Zp, Xp, absZ, A]
        split_ifs <;> [exact abs_nonneg _; exact max_le (le_abs_self _) (abs_nonneg _)]) hbdd_absZ)
  have hZm_nn : 0 ≤ nnIntegral P Zm :=
    nnIntegral_nonneg P
      (fun ω => by dsimp [Zm, Xm]; split_ifs <;> [exact le_rfl; exact le_max_right _ _])
      (nnLowerSet_bddAbove_of_le P (fun ω => by
        dsimp [Zm, Xm, absZ, A]
        split_ifs <;> [exact abs_nonneg _; exact max_le (neg_le_abs _) (abs_nonneg _)]) hbdd_absZ)
  rw [hdiff, abs_le]
  constructor <;> linarith

lemma nnIntegral_abs_Z_le {Ω : Type*} (P : FinAddProb Ω) {X Y : Ω → ℝ}
    (hX : IsMeasurable P.𝒜 X) (hY : IsMeasurable P.𝒜 Y)
    (hid : IdentDist P X Y)
    (hbddY : BddAbove (nnLowerSet P (fun ω => |Y ω|)))
    {M : ℝ} (hM : 0 < M) :
    BddAbove (nnLowerSet P (fun ω => |if |X ω| ≤ M then 0 else X ω|)) ∧
      nnIntegral P (fun ω => |if |X ω| ≤ M then 0 else X ω|) ≤
        nnIntegral P (fun ω => |if |Y ω| ≤ M then 0 else Y ω|) := by
  let absZX : Ω → ℝ := fun ω => |if |X ω| ≤ M then 0 else X ω|
  let absZY : Ω → ℝ := fun ω => |if |Y ω| ≤ M then 0 else Y ω|
  have hAX : {ω | |X ω| ≤ M} ∈ P.𝒜 := isMeasurable_abs P hX (Set.Iic M) Set.ordConnected_Iic
  have hAY : {ω | |Y ω| ≤ M} ∈ P.𝒜 := isMeasurable_abs P hY (Set.Iic M) Set.ordConnected_Iic
  have habsZX_m : IsMeasurable P.𝒜 absZX :=
    isMeasurable_abs P (isMeasurable_piecewise P hAX (isMeasurable_const P 0) hX)
  have habsZY_m : IsMeasurable P.𝒜 absZY :=
    isMeasurable_abs P (isMeasurable_piecewise P hAY (isMeasurable_const P 0) hY)
  have hbddZY : BddAbove (nnLowerSet P absZY) :=
    nnLowerSet_bddAbove_of_le P (fun ω => by dsimp [absZY]; split_ifs <;> simp [abs_nonneg]) hbddY
  have hcap_eq : ∀ C : ℝ, 0 ≤ C →
      bddIntegral P (fun ω => min (absZX ω) C) = bddIntegral P (fun ω => min (absZY ω) C) := by
    intro C hC
    apply bddIntegral_eq_of_identDist_Ici P
      (isMeasurable_min_const P habsZX_m C)
      (isMeasurable_min_const P habsZY_m C)
      ⟨C, fun ω => by
        rw [abs_of_nonneg (le_min (abs_nonneg _) hC)]
        exact min_le_right _ _⟩
      ⟨C, fun ω => by
        rw [abs_of_nonneg (le_min (abs_nonneg _) hC)]
        exact min_le_right _ _⟩
    intro t
    by_cases ht0 : t ≤ 0
    · have h1 : {ω | t ≤ min (absZX ω) C} = Set.univ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, le_min_iff]
        exact ⟨ht0.trans (abs_nonneg _), ht0.trans hC⟩
      have h2 : {ω | t ≤ min (absZY ω) C} = Set.univ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, le_min_iff]
        exact ⟨ht0.trans (abs_nonneg _), ht0.trans hC⟩
      rw [h1, h2]
    · push_neg at ht0
      by_cases htC : C < t
      · have h1 : {ω | t ≤ min (absZX ω) C} = ∅ := by
          ext ω; simp only [Set.mem_setOf_eq, le_min_iff, Set.mem_empty_iff_false, iff_false]
          intro h; linarith [h.2]
        have h2 : {ω | t ≤ min (absZY ω) C} = ∅ := by
          ext ω; simp only [Set.mem_setOf_eq, le_min_iff, Set.mem_empty_iff_false, iff_false]
          intro h; linarith [h.2]
        rw [h1, h2]
      · push_neg at htC
        by_cases htM : t ≤ M
        · have h1 : {ω | t ≤ min (absZX ω) C} = X ⁻¹' Set.Iio (-M) ∪ X ⁻¹' Set.Ioi M := by
            ext ω
            simp only [Set.mem_setOf_eq, le_min_iff, htC, and_true, Set.mem_union,
              Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi, absZX]
            by_cases hle : |X ω| ≤ M
            · simp only [hle, ↓reduceIte, abs_zero]
              have hbounds := abs_le.mp hle
              constructor
              · intro h; linarith
              · rintro (h | h) <;> linarith
            · simp only [hle, ↓reduceIte]
              push_neg at hle
              constructor
              · intro _; exact lt_abs.mp hle |>.symm.imp (by intro h; linarith) (fun h => h)
              · intro _; exact htM.trans hle.le
          have h2 : {ω | t ≤ min (absZY ω) C} = Y ⁻¹' Set.Iio (-M) ∪ Y ⁻¹' Set.Ioi M := by
            ext ω
            simp only [Set.mem_setOf_eq, le_min_iff, htC, and_true, Set.mem_union,
              Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi, absZY]
            by_cases hle : |Y ω| ≤ M
            · simp only [hle, ↓reduceIte, abs_zero]
              have hbounds := abs_le.mp hle
              constructor
              · intro h; linarith
              · rintro (h | h) <;> linarith
            · simp only [hle, ↓reduceIte]
              push_neg at hle
              constructor
              · intro _; exact lt_abs.mp hle |>.symm.imp (by intro h; linarith) (fun h => h)
              · intro _; exact htM.trans hle.le
          have hdX : Disjoint (X ⁻¹' Set.Iio (-M)) (X ⁻¹' Set.Ioi M) :=
            Set.disjoint_left.mpr fun ω h1 h2 => by simp at h1 h2; linarith
          have hdY : Disjoint (Y ⁻¹' Set.Iio (-M)) (Y ⁻¹' Set.Ioi M) :=
            Set.disjoint_left.mpr fun ω h1 h2 => by simp at h1 h2; linarith
          rw [h1, h2,
              P.prob_union (hX _ Set.ordConnected_Iio) (hX _ Set.ordConnected_Ioi) hdX,
              P.prob_union (hY _ Set.ordConnected_Iio) (hY _ Set.ordConnected_Ioi) hdY,
              hid _ Set.ordConnected_Iio, hid _ Set.ordConnected_Ioi]
        · push_neg at htM
          have h1 : {ω | t ≤ min (absZX ω) C} = X ⁻¹' Set.Iic (-t) ∪ X ⁻¹' Set.Ici t := by
            ext ω
            simp only [Set.mem_setOf_eq, le_min_iff, htC, and_true, Set.mem_union,
              Set.mem_preimage, Set.mem_Iic, Set.mem_Ici, absZX]
            by_cases hle : |X ω| ≤ M
            · simp only [hle, ↓reduceIte, abs_zero]
              have hbounds := abs_le.mp hle
              constructor
              · intro h; linarith
              · rintro (h | h) <;> linarith
            · simp only [hle, ↓reduceIte]
              rw [le_abs]
              constructor
              · rintro (h | h)
                · exact Or.inr h
                · exact Or.inl (by linarith)
              · rintro (h | h)
                · exact Or.inr (by linarith)
                · exact Or.inl h
          have h2 : {ω | t ≤ min (absZY ω) C} = Y ⁻¹' Set.Iic (-t) ∪ Y ⁻¹' Set.Ici t := by
            ext ω
            simp only [Set.mem_setOf_eq, le_min_iff, htC, and_true, Set.mem_union,
              Set.mem_preimage, Set.mem_Iic, Set.mem_Ici, absZY]
            by_cases hle : |Y ω| ≤ M
            · simp only [hle, ↓reduceIte, abs_zero]
              have hbounds := abs_le.mp hle
              constructor
              · intro h; linarith
              · rintro (h | h) <;> linarith
            · simp only [hle, ↓reduceIte]
              rw [le_abs]
              constructor
              · rintro (h | h)
                · exact Or.inr h
                · exact Or.inl (by linarith)
              · rintro (h | h)
                · exact Or.inr (by linarith)
                · exact Or.inl h
          have hdX : Disjoint (X ⁻¹' Set.Iic (-t)) (X ⁻¹' Set.Ici t) :=
            Set.disjoint_left.mpr fun ω h1 h2 => by simp at h1 h2; linarith
          have hdY : Disjoint (Y ⁻¹' Set.Iic (-t)) (Y ⁻¹' Set.Ici t) :=
            Set.disjoint_left.mpr fun ω h1 h2 => by simp at h1 h2; linarith
          rw [h1, h2,
              P.prob_union (hX _ Set.ordConnected_Iic) (hX _ Set.ordConnected_Ici) hdX,
              P.prob_union (hY _ Set.ordConnected_Iic) (hY _ Set.ordConnected_Ici) hdY,
              hid _ Set.ordConnected_Iic, hid _ Set.ordConnected_Ici]
  have hub : ∀ r ∈ nnLowerSet P absZX, r ≤ nnIntegral P absZY := by
    rintro r ⟨g, _, hbg, hg_bounds, rfl⟩
    rcases hbg with ⟨Cg, hCg⟩
    let C := max Cg 0
    have hC : 0 ≤ C := le_max_right _ _
    have hle : ∀ ω, g ω ≤ min (absZX ω) C := fun ω =>
      le_min (hg_bounds ω).2 ((abs_le.mp (hCg ω)).2.trans (le_max_left _ _))
    have h1 : bddIntegral P g ≤ bddIntegral P (fun ω => min (absZX ω) C) :=
      bddIntegral_mono P ⟨Cg, hCg⟩
        ⟨C, fun ω => by rw [abs_of_nonneg (le_min (abs_nonneg _) hC)]; exact min_le_right _ _⟩ hle
    rw [hcap_eq C hC] at h1
    have h2 : bddIntegral P (fun ω => min (absZY ω) C) ≤ nnIntegral P absZY :=
      bddIntegral_le_nnIntegral P (isMeasurable_min_const P habsZY_m C)
        ⟨C, fun ω => by rw [abs_of_nonneg (le_min (abs_nonneg _) hC)]; exact min_le_right _ _⟩
        (fun ω => ⟨le_min (abs_nonneg _) hC, min_le_left _ _⟩) hbddZY
    exact h1.trans h2
  exact ⟨⟨nnIntegral P absZY, hub⟩, csSup_le (nnLowerSet_nonempty P fun ω => abs_nonneg _) hub⟩

/-! ### Section 6: Partition simple approximation for truncated Y_i and Chebyshev -/

noncomputable def truncInterval (M : ℝ) (N : ℕ) (r : Fin (N + 3)) : Set ℝ :=
  if r.val < N then
    Set.Ico (-M + (r.val : ℝ) * (2 * M) / (N : ℝ))
      (-M + ((r.val : ℝ) + 1) * (2 * M) / (N : ℝ))
  else if r.val = N then
    Set.Icc M M
  else if r.val = N + 1 then
    Set.Iio (-M)
  else
    Set.Ioi M

noncomputable def truncVal (M : ℝ) (N : ℕ) (r : Fin (N + 3)) : ℝ :=
  if r.val < N then
    -M + (r.val : ℝ) * (2 * M) / (N : ℝ)
  else if r.val = N then
    M
  else
    0

lemma truncInterval_ordConnected (M : ℝ) (N : ℕ) (r : Fin (N + 3)) :
    (truncInterval M N r).OrdConnected := by
  dsimp [truncInterval]
  split_ifs
  · exact Set.ordConnected_Ico
  · exact Set.ordConnected_Icc
  · exact Set.ordConnected_Iio
  · exact Set.ordConnected_Ioi

lemma truncVal_abs_le {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 0 < N) (r : Fin (N + 3)) :
    |truncVal M N r| ≤ M := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  dsimp [truncVal]
  split_ifs with h1 h2
  · rw [abs_le]
    have hnn : 0 ≤ (r.val : ℝ) * (2 * M) / (N : ℝ) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hNr.le
    have hle : (r.val : ℝ) * (2 * M) / (N : ℝ) ≤ 2 * M := by
      rw [div_le_iff₀ hNr]
      have hrN : (r.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_of_lt h1)
      nlinarith
    constructor <;> linarith
  · rw [abs_of_pos hM]
  · simp [hM.le]

noncomputable def truncStep {Ω : Type*} (P : FinAddProb Ω) (X : Ω → ℝ)
    (hX : IsMeasurable P.𝒜 X) (M : ℝ) (N : ℕ) : SimpleFun P.𝒜 where
  n := N + 3
  val := truncVal M N
  set := fun r => X ⁻¹' truncInterval M N r
  mem := fun r => hX _ (truncInterval_ordConnected M N r)

lemma truncStep_bounds {Ω : Type*} (P : FinAddProb Ω) (X : Ω → ℝ)
    (hX : IsMeasurable P.𝒜 X) {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 0 < N) (ω : Ω) :
    let Y := if |X ω| ≤ M then X ω else 0
    (truncStep P X hX M N).eval ω ≤ Y ∧
      Y ≤ (truncStep P X hX M N).eval ω + 2 * M / (N : ℝ) ∧
      |(truncStep P X hX M N).eval ω| ≤ M := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hstep : 0 < 2 * M / (N : ℝ) := div_pos (by linarith) hNr
  have hunique : ∀ r t : Fin (N + 3),
      X ω ∈ truncInterval M N r → X ω ∈ truncInterval M N t → r = t := by
    intro r t hr ht
    by_contra hne
    have hval_ne : r.val ≠ t.val := fun h => hne (Fin.ext h)
    have hlt_imp : ∀ u v : Fin (N + 3), u.val < v.val →
        X ω ∈ truncInterval M N u → X ω ∈ truncInterval M N v → False := by
      intro u v huv hu hv
      dsimp [truncInterval] at hu hv
      by_cases huN : u.val < N
      · simp only [huN, ↓reduceIte, Set.mem_Ico] at hu
        have hu_hi : X ω < M := by
          have h1 : (u.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast huN
          have h2 : -M + ((u.val : ℝ) + 1) * (2 * M) / (N : ℝ) ≤ M := by
            have hc : -M + (N : ℝ) * (2 * M) / (N : ℝ) = M := by field_simp [hNr.ne']; ring
            calc
              -M + ((u.val : ℝ) + 1) * (2 * M) / (N : ℝ)
                  ≤ -M + (N : ℝ) * (2 * M) / (N : ℝ) := by gcongr
              _ = M := hc
          linarith
        have hu_lo : -M ≤ X ω := by
          have hnn : 0 ≤ (u.val : ℝ) * (2 * M) / (N : ℝ) :=
            div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hNr.le
          linarith
        split_ifs at hv with hv1 hv2 hv3
        · simp only [Set.mem_Ico] at hv
          have h1 : (u.val : ℝ) + 1 ≤ (v.val : ℝ) := by exact_mod_cast huv
          have h2 : -M + ((u.val : ℝ) + 1) * (2 * M) / (N : ℝ) ≤
              -M + (v.val : ℝ) * (2 * M) / (N : ℝ) := by gcongr
          linarith
        · simp only [Set.mem_Icc] at hv; linarith
        · simp only [Set.mem_Iio] at hv; linarith
        · simp only [Set.mem_Ioi] at hv; linarith
      · have hu_ge : N ≤ u.val := Nat.le_of_not_lt huN
        have hv_gt : N < v.val := lt_of_le_of_lt hu_ge huv
        have hvN : ¬(v.val < N) := by omega
        have hvNeq : v.val ≠ N := by omega
        by_cases huEq : u.val = N
        · have hu' : X ω = M := by
            have h1 : X ω ∈ Set.Icc M M := by simpa [huN, huEq] using hu
            exact le_antisymm h1.2 h1.1
          by_cases hv1 : v.val = N + 1
          · have hv' : X ω < -M := by simpa [hvN, hvNeq, hv1] using hv
            linarith
          · have hv' : M < X ω := by simpa [hvN, hvNeq, hv1] using hv
            linarith
        · have hu1 : u.val = N + 1 := by omega
          have hv1 : v.val ≠ N + 1 := by omega
          have hu' : X ω < -M := by simpa [huN, huEq, hu1] using hu
          have hv' : M < X ω := by simpa [hvN, hvNeq, hv1] using hv
          linarith
    rcases lt_or_gt_of_ne hval_ne with h | h
    · exact hlt_imp r t h hr ht
    · exact hlt_imp t r h ht hr
  have hex : ∃ r₀ : Fin (N + 3), X ω ∈ truncInterval M N r₀ ∧
      truncVal M N r₀ ≤ (if |X ω| ≤ M then X ω else 0) ∧
      (if |X ω| ≤ M then X ω else 0) ≤ truncVal M N r₀ + 2 * M / (N : ℝ) := by
    by_cases hlt1 : X ω < -M
    · have hnot : ¬(|X ω| ≤ M) := by rw [abs_le]; push_neg; intro h; linarith
      refine ⟨⟨N + 1, by omega⟩, ?_, ?_, ?_⟩
      · simp [truncInterval, hlt1]
      · simp [truncVal, hnot]
      · simp [truncVal, hnot, hstep.le]
    · push_neg at hlt1
      by_cases hgt1 : M < X ω
      · have hnot : ¬(|X ω| ≤ M) := by rw [abs_le]; push_neg; intro _; exact hgt1
        refine ⟨⟨N + 2, by omega⟩, ?_, ?_, ?_⟩
        · simp [truncInterval, hgt1]
        · simp [truncVal, hnot]
        · simp [truncVal, hnot, hstep.le]
      · push_neg at hgt1
        have hleM : |X ω| ≤ M := abs_le.mpr ⟨hlt1, hgt1⟩
        by_cases hEq : X ω = M
        · refine ⟨⟨N, by omega⟩, ?_, ?_, ?_⟩
          · simp [truncInterval, hEq]
          · rw [if_pos hleM, hEq]; simp [truncVal]
          · rw [if_pos hleM, hEq]; simp [truncVal, hstep.le]
        · have hltM : X ω < M := lt_of_le_of_ne hgt1 hEq
          let x : ℝ := (X ω + M) / (2 * M / (N : ℝ))
          have hx0 : 0 ≤ x := div_nonneg (by linarith) hstep.le
          have hxN : x < (N : ℝ) := by
            rw [div_lt_iff₀ hstep]
            have hc : (N : ℝ) * (2 * M / (N : ℝ)) = 2 * M := by field_simp [hNr.ne']
            linarith
          let k : ℕ := Nat.floor x
          have hkN : k < N := (Nat.floor_lt hx0).mpr hxN
          have hk1 : (k : ℝ) ≤ x := Nat.floor_le hx0
          have hk2 : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
          have hlo : -M + (k : ℝ) * (2 * M) / (N : ℝ) ≤ X ω := by
            have hm := (le_div_iff₀ hstep).mp hk1
            have : (k : ℝ) * (2 * M / (N : ℝ)) = (k : ℝ) * (2 * M) / (N : ℝ) := by ring
            linarith
          have hhi : X ω < -M + ((k : ℝ) + 1) * (2 * M) / (N : ℝ) := by
            have hm := (div_lt_iff₀ hstep).mp hk2
            have : ((k : ℝ) + 1) * (2 * M / (N : ℝ)) = ((k : ℝ) + 1) * (2 * M) / (N : ℝ) := by ring
            linarith
          refine ⟨⟨k, by omega⟩, ?_, ?_, ?_⟩
          · simp only [truncInterval, hkN, ↓reduceIte, Set.mem_Ico]
            exact ⟨hlo, hhi⟩
          · simp only [truncVal, hkN, ↓reduceIte, hleM]
            exact hlo
          · simp only [truncVal, hkN, ↓reduceIte, hleM]
            have : -M + ((k : ℝ) + 1) * (2 * M) / (N : ℝ) =
                -M + (k : ℝ) * (2 * M) / (N : ℝ) + 2 * M / (N : ℝ) := by ring
            linarith
  rcases hex with ⟨r₀, hr₀, hlo, hhi⟩
  have heval : (truncStep P X hX M N).eval ω = truncVal M N r₀ := by
    simp only [truncStep, SimpleFun.eval]
    rw [Finset.sum_eq_single r₀]
    · simp [Set.indicator, hr₀]
    · intro r _ hrr₀
      have hr : ω ∉ X ⁻¹' truncInterval M N r := fun h => hrr₀ (hunique r r₀ h hr₀)
      simp [Set.indicator, hr]
    · intro h; exact False.elim (h (Finset.mem_univ r₀))
  rw [heval]
  exact ⟨hlo, hhi, truncVal_abs_le hM hN r₀⟩

lemma truncStep_integral_eq {Ω : Type*} (P : FinAddProb Ω) {X Y : Ω → ℝ}
    (hX : IsMeasurable P.𝒜 X) (hY : IsMeasurable P.𝒜 Y) (hid : IdentDist P X Y)
    (M : ℝ) (N : ℕ) :
    (truncStep P X hX M N).integral P = (truncStep P Y hY M N).integral P := by
  simp only [truncStep, SimpleFun.integral]
  apply Finset.sum_congr rfl
  intro r _
  rw [hid _ (truncInterval_ordConnected M N r)]

lemma truncStep_mul_integral_indep {Ω : Type*} (P : FinAddProb Ω) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, IsMeasurable P.𝒜 (X i)) (hind : Indep P X)
    (M : ℝ) (N : ℕ) {i j : ℕ} (hij : i ≠ j) :
    (simpleMul P (truncStep P (X i) (hX i) M N) (truncStep P (X j) (hX j) M N)).integral P =
      (truncStep P (X i) (hX i) M N).integral P * (truncStep P (X j) (hX j) M N).integral P := by
  rw [simpleMul_integral]
  simp only [truncStep, SimpleFun.integral, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro t _
  let I : ℕ → Set ℝ := fun k => if k = i then truncInterval M N r else truncInterval M N t
  have hI : ∀ k ∈ ({i, j} : Finset ℕ), (I k).OrdConnected := by
    intro k _
    dsimp [I]
    split_ifs <;> exact truncInterval_ordConnected M N _
  have hp := hind ({i, j} : Finset ℕ) I hI
  have hinter : (⋂ k ∈ ({i, j} : Finset ℕ), X k ⁻¹' I k) =
      X i ⁻¹' truncInterval M N r ∩ X j ⁻¹' truncInterval M N t := by
    ext ω
    simp [I, hij.symm]
  have hprod : (∏ k ∈ ({i, j} : Finset ℕ), P.prob (X k ⁻¹' I k)) =
      P.prob (X i ⁻¹' truncInterval M N r) * P.prob (X j ⁻¹' truncInterval M N t) := by
    rw [Finset.prod_pair hij]
    simp [I, hij.symm]
  rw [hinter, hprod] at hp
  rw [hp]
  ring

lemma chebyshev_truncStep {Ω : Type*} (P : FinAddProb Ω) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, IsMeasurable P.𝒜 (X i))
    (hid : ∀ i, IdentDist P (X i) (X 0))
    (hind : Indep P X)
    {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 0 < N)
    {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η) :
    let s := fun i => truncStep P (X i) (hX i) M N
    let μs := (s 0).integral P
    let avg : SimpleFun P.𝒜 := simpleSub (simpleSmul (1 / (n : ℝ)) (simpleFinSum P n s)) (simpleConst P μs)
    {ω | η ≤ |avg.eval ω|} ∈ P.𝒜 ∧
      P.prob {ω | η ≤ |avg.eval ω|} ≤ M ^ 2 / ((n : ℝ) * η ^ 2) := by
  intro s μs avg
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hset_eq : {ω | η ≤ |avg.eval ω|} = {ω | η ^ 2 ≤ (simpleMul P avg avg).eval ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, simpleMul_eval]
    rw [← sq, ← sq_abs (avg.eval ω)]
    constructor
    · intro h; nlinarith [abs_nonneg (avg.eval ω)]
    · intro h; nlinarith [abs_nonneg (avg.eval ω)]
  have hmem : {ω | η ≤ |avg.eval ω|} ∈ P.𝒜 := by
    rw [hset_eq]
    exact simple_preimage_mem P (simpleMul P avg avg) (Set.Ici (η ^ 2))
  refine ⟨hmem, ?_⟩
  rw [hset_eq]
  have hmarkov := simple_markov P (simpleMul P avg avg)
    (fun ω => by rw [simpleMul_eval]; exact mul_self_nonneg _)
    (sq_pos_of_pos hη)
  let c : ℕ → SimpleFun P.𝒜 := fun i => simpleSub (s i) (simpleConst P μs)
  have havg_eq : ∀ ω, avg.eval ω = (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, (c i).eval ω := by
    intro ω
    dsimp [avg, c]
    rw [simpleSub_eval, simpleSmul_eval, simpleFinSum_eval, simpleConst_eval]
    simp_rw [simpleSub_eval, simpleConst_eval]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hnr.ne']
  let q : SimpleFun P.𝒜 :=
    simpleSmul (1 / (n : ℝ) ^ 2)
      (simpleFinSum P n fun i => simpleFinSum P n fun j => simpleMul P (c i) (c j))
  have hq_eval : ∀ ω, (simpleMul P avg avg).eval ω = q.eval ω := by
    intro ω
    rw [simpleMul_eval, havg_eq ω]
    dsimp [q]
    rw [simpleSmul_eval, simpleFinSum_eval]
    simp_rw [simpleFinSum_eval, simpleMul_eval]
    rw [← Finset.sum_mul_sum]
    ring
  have hsq_int : (simpleMul P avg avg).integral P =
      (1 / (n : ℝ) ^ 2) * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (simpleMul P (c i) (c j)).integral P := by
    rw [simple_integral_congr P hq_eval]
    dsimp [q]
    rw [simpleSmul_integral, simpleFinSum_integral]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [simpleFinSum_integral]
  have hc_cross : ∀ i j, i ≠ j → (simpleMul P (c i) (c j)).integral P = 0 := by
    intro i j hij
    let t : SimpleFun P.𝒜 :=
      simpleAdd
        (simpleSub (simpleMul P (s i) (s j)) (simpleSmul μs (s i)))
        (simpleSub (simpleConst P (μs ^ 2)) (simpleSmul μs (s j)))
    have ht : ∀ ω, (simpleMul P (c i) (c j)).eval ω = t.eval ω := by
      intro ω
      dsimp [c, t]
      rw [simpleMul_eval, simpleSub_eval, simpleSub_eval, simpleConst_eval,
          simpleAdd_eval, simpleSub_eval, simpleSub_eval, simpleMul_eval,
          simpleSmul_eval, simpleSmul_eval, simpleConst_eval]
      ring
    rw [simple_integral_congr P ht]
    dsimp [t]
    rw [simpleAdd_integral, simpleSub_integral, simpleSub_integral,
        simpleSmul_integral, simpleSmul_integral, simpleConst_integral,
        truncStep_mul_integral_indep P hX hind M N hij,
        truncStep_integral_eq P (hX i) (hX 0) (hid i) M N,
        truncStep_integral_eq P (hX j) (hX 0) (hid j) M N]
    dsimp [μs]
    ring
  have hc_diag : ∀ i, (simpleMul P (c i) (c i)).integral P ≤ M ^ 2 := by
    intro i
    let t : SimpleFun P.𝒜 :=
      simpleSub (simpleAdd (simpleMul P (s i) (s i)) (simpleConst P (μs ^ 2)))
        (simpleSmul (2 * μs) (s i))
    have ht : ∀ ω, (simpleMul P (c i) (c i)).eval ω = t.eval ω := by
      intro ω
      dsimp [c, t]
      rw [simpleMul_eval, simpleSub_eval, simpleConst_eval,
          simpleSub_eval, simpleAdd_eval, simpleMul_eval, simpleConst_eval, simpleSmul_eval]
      ring
    rw [simple_integral_congr P ht]
    dsimp [t]
    rw [simpleSub_integral, simpleAdd_integral, simpleConst_integral, simpleSmul_integral,
        truncStep_integral_eq P (hX i) (hX 0) (hid i) M N]
    have hsi_sq : (simpleMul P (s i) (s i)).integral P ≤ M ^ 2 := by
      have hle : ∀ ω, (simpleMul P (s i) (s i)).eval ω ≤ (simpleConst P (M ^ 2)).eval ω := by
        intro ω
        rw [simpleMul_eval, simpleConst_eval, ← sq]
        have hb := (truncStep_bounds P (X i) (hX i) hM hN ω).2.2
        have habs : |((s i).eval ω)| ≤ M := hb
        nlinarith [sq_abs ((s i).eval ω), abs_nonneg ((s i).eval ω)]
      simpa [simpleConst_integral] using simple_integral_mono P hle
    have hsq_nn : 0 ≤ μs ^ 2 := sq_nonneg μs
    dsimp [μs]
    linarith
  have hsum_le : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (simpleMul P (c i) (c j)).integral P ≤ (n : ℝ) * M ^ 2 := by
    have hinner : ∀ i ∈ Finset.range n,
        ∑ j ∈ Finset.range n, (simpleMul P (c i) (c j)).integral P ≤ M ^ 2 := by
      intro i hi
      rw [Finset.sum_eq_single i]
      · exact hc_diag i
      · intro j _ hji; exact hc_cross i j hji.symm
      · intro h; exact False.elim (h hi)
    calc
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (simpleMul P (c i) (c j)).integral P
          ≤ ∑ _i ∈ Finset.range n, M ^ 2 := Finset.sum_le_sum hinner
      _ = (n : ℝ) * M ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hint_le : (simpleMul P avg avg).integral P ≤ M ^ 2 / (n : ℝ) := by
    rw [hsq_int]
    have h1 : (1 / (n : ℝ) ^ 2) * ((n : ℝ) * M ^ 2) = M ^ 2 / (n : ℝ) := by
      field_simp [hnr.ne']
    calc
      (1 / (n : ℝ) ^ 2) * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          (simpleMul P (c i) (c j)).integral P
          ≤ (1 / (n : ℝ) ^ 2) * ((n : ℝ) * M ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = M ^ 2 / (n : ℝ) := h1
  have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
  rw [le_div_iff₀ (mul_pos hnr hη2)]
  have h3 : η ^ 2 * P.prob {ω | η ^ 2 ≤ (simpleMul P avg avg).eval ω} ≤ M ^ 2 / (n : ℝ) :=
    hmarkov.trans hint_le
  have h4 := (le_div_iff₀ hnr).mp h3
  linarith

/-! ### Section 7: Tail Markov bound and final WLLN proof -/

lemma tail_markov_bound {Ω : Type*} (P : FinAddProb Ω) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, IsMeasurable P.𝒜 (X i))
    (hid : ∀ i, IdentDist P (X i) (X 0))
    (hint : IsIntegrable P (X 0))
    {M : ℝ} (hM : 0 < M) {n : ℕ} (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) {η : ℝ} (hη : 0 < η) :
    ∃ B : Set Ω, B ∈ P.𝒜 ∧
      (∀ ω, (n : ℝ) * ε / 3 ≤
          ∑ i ∈ Finset.range n, |if |X i ω| ≤ M then 0 else X i ω| → ω ∈ B) ∧
      P.prob B ≤ (3 / ε) * (nnIntegral P (fun ω => |if |X 0 ω| ≤ M then 0 else X 0 ω|) + η) := by
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hne : 0 < (n : ℝ) * ε := mul_pos hnr hε
  obtain ⟨K, hK⟩ := exists_nat_gt ((n : ℝ) * ε / η)
  have hKpos : 0 < K := by
    by_contra h
    have h0 : K = 0 := by omega
    subst h0
    have hpos : 0 < (n : ℝ) * ε / η := div_pos hne hη
    simp at hK
    linarith
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  have hwidth : (n : ℝ) * ε / (K : ℝ) ≤ η := by
    rw [div_le_iff₀ hKr]
    have h1 := (div_lt_iff₀ hη).mp hK
    linarith
  let absZ : ℕ → Ω → ℝ := fun i ω => |if |X i ω| ≤ M then 0 else X i ω|
  let W : ℕ → Ω → ℝ := fun i ω => min (absZ i ω) ((n : ℝ) * ε)
  have hW_meas : ∀ i, IsMeasurable P.𝒜 (W i) := fun i => by
    have hAi : {ω | |X i ω| ≤ M} ∈ P.𝒜 :=
      isMeasurable_abs P (hX i) (Set.Iic M) Set.ordConnected_Iic
    exact isMeasurable_min_const P
      (isMeasurable_abs P (isMeasurable_piecewise P hAi (isMeasurable_const P 0) (hX i))) _
  let u : ℕ → SimpleFun P.𝒜 := fun i => lowerStep P (W i) (hW_meas i) 0 ((n : ℝ) * ε) K
  let t : ℕ → SimpleFun P.𝒜 := fun i => simpleAdd (u i) (simpleConst P ((n : ℝ) * ε / (K : ℝ)))
  let T : SimpleFun P.𝒜 := simpleFinSum P n t
  let B : Set Ω := {ω | (n : ℝ) * ε / 3 ≤ T.eval ω}
  have hBmem : B ∈ P.𝒜 := simple_preimage_mem P T (Set.Ici ((n : ℝ) * ε / 3))
  have hW_bounds : ∀ i ω, 0 ≤ W i ω ∧ W i ω ≤ (n : ℝ) * ε := fun i ω =>
    ⟨le_min (abs_nonneg _) hne.le, min_le_right _ _⟩
  have hu_nn : ∀ i ω, 0 ≤ (u i).eval ω := fun i ω => by
    have h1 : ∀ j : Fin (K + 1), 0 ≤ (u i).val j := fun j => by
      dsimp [u, lowerStep]
      split_ifs
      · positivity
      · exact hne.le
    simp only [SimpleFun.eval]
    apply Finset.sum_nonneg
    intro j _
    by_cases h : ω ∈ (u i).set j
    · simp [Set.indicator, h, h1 j]
    · simp [Set.indicator, h]
  have ht_ge_W : ∀ i ω, W i ω ≤ (t i).eval ω := fun i ω => by
    dsimp [t]
    rw [simpleAdd_eval, simpleConst_eval]
    have hb := (lowerStep_bounds P (W i) (hW_meas i) hKpos (hW_bounds i) ω).2
    simpa [sub_zero] using hb
  have ht_nn : ∀ i ω, 0 ≤ (t i).eval ω := fun i ω =>
    (hW_bounds i ω).1.trans (ht_ge_W i ω)
  have hT_nn : ∀ ω, 0 ≤ T.eval ω := fun ω => by
    dsimp [T]
    rw [simpleFinSum_eval]
    exact Finset.sum_nonneg fun i _ => ht_nn i ω
  have hcover : ∀ ω, (n : ℝ) * ε / 3 ≤ ∑ i ∈ Finset.range n, absZ i ω → ω ∈ B := by
    intro ω hsum
    show (n : ℝ) * ε / 3 ≤ T.eval ω
    rw [show T.eval ω = ∑ i ∈ Finset.range n, (t i).eval ω from simpleFinSum_eval P n t ω]
    have hW_sum : (n : ℝ) * ε / 3 ≤ ∑ i ∈ Finset.range n, W i ω := by
      by_cases hex : ∃ i ∈ Finset.range n, (n : ℝ) * ε ≤ absZ i ω
      · rcases hex with ⟨i₀, hi₀, hbig⟩
        have hWi₀ : W i₀ ω = (n : ℝ) * ε := min_eq_right hbig
        have hge : W i₀ ω ≤ ∑ i ∈ Finset.range n, W i ω :=
          Finset.single_le_sum (fun i _ => (hW_bounds i ω).1) hi₀
        linarith
      · push_neg at hex
        have heq : ∑ i ∈ Finset.range n, W i ω = ∑ i ∈ Finset.range n, absZ i ω := by
          apply Finset.sum_congr rfl
          intro i hi
          exact min_eq_left (hex i hi).le
        linarith
    exact hW_sum.trans (Finset.sum_le_sum fun i _ => ht_ge_W i ω)
  have ht_int_le : ∀ i, (t i).integral P ≤ nnIntegral P (absZ 0) + η := by
    intro i
    dsimp [t]
    rw [simpleAdd_integral, simpleConst_integral]
    have hZi := nnIntegral_abs_Z_le P (hX i) (hX 0) (hid i) hint.2 hM
    have hu_le : (u i).integral P ≤ nnIntegral P (absZ i) := by
      rw [← bddIntegral_simple P (u i)]
      apply bddIntegral_le_nnIntegral P (simple_isMeasurable P (u i)) (simple_isBounded P (u i))
      · intro ω
        exact ⟨hu_nn i ω,
          ((lowerStep_bounds P (W i) (hW_meas i) hKpos (hW_bounds i) ω).1).trans (min_le_left _ _)⟩
      · exact hZi.1
    linarith [hZi.2]
  have hT_int_le : T.integral P ≤ (n : ℝ) * (nnIntegral P (absZ 0) + η) := by
    dsimp [T]
    rw [simpleFinSum_integral]
    calc
      ∑ i ∈ Finset.range n, (t i).integral P
          ≤ ∑ _i ∈ Finset.range n, (nnIntegral P (absZ 0) + η) :=
            Finset.sum_le_sum fun i _ => ht_int_le i
      _ = (n : ℝ) * (nnIntegral P (absZ 0) + η) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmarkov := simple_markov P T hT_nn (show 0 < (n : ℝ) * ε / 3 by positivity)
  have hprob_le : P.prob B ≤ (3 / ε) * (nnIntegral P (absZ 0) + η) := by
    have h1 : (n : ℝ) * ε / 3 * P.prob B ≤ (n : ℝ) * (nnIntegral P (absZ 0) + η) :=
      hmarkov.trans hT_int_le
    have hpos : 0 < (n : ℝ) * ε / 3 := by positivity
    have h2 : P.prob B ≤ ((n : ℝ) * (nnIntegral P (absZ 0) + η)) / ((n : ℝ) * ε / 3) :=
      (le_div_iff₀' hpos).mpr h1
    have hcalc : ((n : ℝ) * (nnIntegral P (absZ 0) + η)) / ((n : ℝ) * ε / 3) =
        (3 / ε) * (nnIntegral P (absZ 0) + η) := by
      field_simp [hnr.ne', hε.ne']
    linarith
  exact ⟨B, hBmem, hcover, hprob_le⟩

lemma wlln_main :
    ∀ (Ω : Type) (P : FinAddProb Ω) (X : ℕ → Ω → ℝ),
      (∀ i, IsMeasurable P.𝒜 (X i)) →
      (∀ n, IsMeasurable P.𝒜 (fun ω => ∑ i ∈ Finset.range n, X i ω)) →
      (∀ i, IdentDist P (X i) (X 0)) →
      Indep P X →
      IsIntegrable P (X 0) →
      ∀ ε : ℝ, 0 < ε →
        Filter.Tendsto
          (fun n : ℕ =>
            P.prob {ω | ε ≤ |(∑ i ∈ Finset.range n, X i ω) / (n : ℝ) - faIntegral P (X 0)|})
          Filter.atTop (nhds 0) := by
  intro Ω P X hX hsum hid hind hint ε hε
  rw [Metric.tendsto_atTop]
  intro γ hγ
  set μ : ℝ := faIntegral P (X 0)
  let δ : ℝ := min (ε / 13) (ε * γ / 25)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨M, hM, htail⟩ := nnIntegral_tail_small P hint hδ
  have htail_lt1 : nnIntegral P (fun ω => |if |X 0 ω| ≤ M then 0 else X 0 ω|) < ε / 6 := by
    have h1 : δ ≤ ε / 13 := min_le_left _ _
    linarith
  have htail_lt2 : nnIntegral P (fun ω => |if |X 0 ω| ≤ M then 0 else X 0 ω|) < ε * γ / 12 := by
    have h1 : δ ≤ ε * γ / 25 := min_le_right _ _
    have hpos : 0 < ε * γ := mul_pos hε hγ
    linarith
  let Y : ℕ → Ω → ℝ := fun i ω => if |X i ω| ≤ M then X i ω else 0
  let Z : ℕ → Ω → ℝ := fun i ω => if |X i ω| ≤ M then 0 else X i ω
  have hmean_diff : |μ - bddIntegral P (Y 0)| < ε / 6 :=
    lt_of_le_of_lt (faIntegral_sub_bddIntegral_Y_le P hint hM) htail_lt1
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / (ε / 12))
  have hNpos : 0 < N := by
    by_contra h
    have h0 : N = 0 := by omega
    subst h0
    have hpos : 0 < 2 * M / (ε / 12) := div_pos (by linarith) (by linarith)
    simp at hN
    linarith
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hstep_lt : 2 * M / (N : ℝ) < ε / 12 := by
    rw [div_lt_iff₀ hNr]
    have h1 := (div_lt_iff₀ (show 0 < ε / 12 by linarith)).mp hN
    linarith
  let s : ℕ → SimpleFun P.𝒜 := fun i => truncStep P (X i) (hX i) M N
  let μs : ℝ := (s 0).integral P
  have hbY0 : IsBounded (Y 0) := ⟨M, fun ω => by dsimp [Y]; split_ifs with h <;> simp [h, hM.le]⟩
  have hμs_lo : μs ≤ bddIntegral P (Y 0) :=
    simple_le_bddIntegral P hbY0 fun ω => (truncStep_bounds P (X 0) (hX 0) hM hNpos ω).1
  have hμs_hi : bddIntegral P (Y 0) ≤ μs + 2 * M / (N : ℝ) := by
    have h := bddIntegral_le_simple P hbY0
      (s := simpleAdd (s 0) (simpleConst P (2 * M / (N : ℝ))))
      (fun ω => by
        rw [simpleAdd_eval, simpleConst_eval]
        exact (truncStep_bounds P (X 0) (hX 0) hM hNpos ω).2.1)
    rwa [simpleAdd_integral, simpleConst_integral] at h
  have hμs_diff : |bddIntegral P (Y 0) - μs| < ε / 12 := by
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (9 * M ^ 2 / ((γ / 2) * ε ^ 2))
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn1 : 0 < n := lt_of_lt_of_le zero_lt_one ((le_max_right N₀ 1).trans hn)
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_big : 9 * M ^ 2 / ((n : ℝ) * ε ^ 2) < γ / 2 := by
    have hN₀le : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left N₀ 1).trans hn
    have hgt : 9 * M ^ 2 / ((γ / 2) * ε ^ 2) < (n : ℝ) := lt_of_lt_of_le hN₀ hN₀le
    have hden : 0 < (γ / 2) * ε ^ 2 := by positivity
    have hmul := (div_lt_iff₀ hden).mp hgt
    rw [div_lt_iff₀ (mul_pos hnr (sq_pos_of_pos hε))]
    linarith
  let E : Set Ω := {ω | ε ≤ |(∑ i ∈ Finset.range n, X i ω) / (n : ℝ) - μ|}
  have hEmem : E ∈ P.𝒜 := by
    have hEq : E =
        (fun ω => ∑ i ∈ Finset.range n, X i ω) ⁻¹' Set.Ici ((n : ℝ) * (μ + ε)) ∪
        (fun ω => ∑ i ∈ Finset.range n, X i ω) ⁻¹' Set.Iic ((n : ℝ) * (μ - ε)) := by
      ext ω
      simp only [E, Set.mem_setOf_eq, Set.mem_union, Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
      rw [le_abs]
      constructor
      · rintro (h | h)
        · left
          have h1 : μ + ε ≤ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ) := by linarith
          exact (le_div_iff₀' hnr).mp h1
        · right
          have h1 : (∑ i ∈ Finset.range n, X i ω) / (n : ℝ) ≤ μ - ε := by linarith
          exact (div_le_iff₀' hnr).mp h1
      · rintro (h | h)
        · left
          have h1 := (le_div_iff₀' hnr).mpr h
          linarith
        · right
          have h1 := (div_le_iff₀' hnr).mpr h
          linarith
    rw [hEq]
    exact P.union_mem (hsum n _ Set.ordConnected_Ici) (hsum n _ Set.ordConnected_Iic)
  let avg : SimpleFun P.𝒜 :=
    simpleSub (simpleSmul (1 / (n : ℝ)) (simpleFinSum P n s)) (simpleConst P μs)
  let A : Set Ω := {ω | ε / 3 ≤ |avg.eval ω|}
  have hCheb := chebyshev_truncStep P hX hid hind hM hNpos hn1 (show 0 < ε / 3 by linarith)
  have hAmem : A ∈ P.𝒜 := hCheb.1
  have hAprob : P.prob A < γ / 2 := by
    have hcalc : M ^ 2 / ((n : ℝ) * (ε / 3) ^ 2) = 9 * M ^ 2 / ((n : ℝ) * ε ^ 2) := by
      field_simp [hnr.ne', hε.ne']
      ring
    linarith [hCheb.2]
  obtain ⟨B, hBmem, hBcover, hBprob⟩ :=
    tail_markov_bound P hX hid hint hM hn1 hε (show 0 < ε * γ / 12 by positivity)
  have hBprob_lt : P.prob B < γ / 2 := by
    have h1 : nnIntegral P (fun ω => |if |X 0 ω| ≤ M then 0 else X 0 ω|) + ε * γ / 12 <
        ε * γ / 6 := by linarith
    have h2 : (3 / ε) * (nnIntegral P (fun ω => |if |X 0 ω| ≤ M then 0 else X 0 ω|) + ε * γ / 12) <
        (3 / ε) * (ε * γ / 6) := mul_lt_mul_of_pos_left h1 (by positivity)
    have hcalc : (3 / ε) * (ε * γ / 6) = γ / 2 := by field_simp [hε.ne']; ring
    linarith
  have hsub : E ⊆ A ∪ B := by
    intro ω hωE
    have hdecomp : (∑ i ∈ Finset.range n, X i ω) / (n : ℝ) - μ =
        avg.eval ω +
        ((∑ i ∈ Finset.range n, (Y i ω - (s i).eval ω)) / (n : ℝ)) +
        (μs - bddIntegral P (Y 0)) +
        (bddIntegral P (Y 0) - μ) +
        (∑ i ∈ Finset.range n, Z i ω) / (n : ℝ) := by
      have hXZ : ∀ i, X i ω = Y i ω + Z i ω := fun i => by
        dsimp [Y, Z]; split_ifs <;> ring
      have havg_val : avg.eval ω = (∑ i ∈ Finset.range n, (s i).eval ω) / (n : ℝ) - μs := by
        dsimp [avg]
        rw [simpleSub_eval, simpleSmul_eval, simpleFinSum_eval, simpleConst_eval]
        ring
      rw [havg_val]
      have hsum_eq : ∑ i ∈ Finset.range n, X i ω =
          ∑ i ∈ Finset.range n, (s i).eval ω +
          ∑ i ∈ Finset.range n, (Y i ω - (s i).eval ω) +
          ∑ i ∈ Finset.range n, Z i ω := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [hXZ i]
        ring
      rw [hsum_eq]
      ring
    have hY_err : |(∑ i ∈ Finset.range n, (Y i ω - (s i).eval ω)) / (n : ℝ)| < ε / 12 := by
      rw [abs_div, abs_of_pos hnr, div_lt_iff₀ hnr]
      have h1 : |∑ i ∈ Finset.range n, (Y i ω - (s i).eval ω)| ≤
          ∑ i ∈ Finset.range n, |Y i ω - (s i).eval ω| := Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ i ∈ Finset.range n, |Y i ω - (s i).eval ω| ≤
          ∑ _i ∈ Finset.range n, (2 * M / (N : ℝ)) := by
        apply Finset.sum_le_sum
        intro i _
        have hb := truncStep_bounds P (X i) (hX i) hM hNpos ω
        rw [abs_le]
        constructor <;> linarith [hb.1, hb.2.1]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
      have h3 : (n : ℝ) * (2 * M / (N : ℝ)) < (n : ℝ) * (ε / 12) :=
        mul_lt_mul_of_pos_left hstep_lt hnr
      linarith
    have hZ_err : |(∑ i ∈ Finset.range n, Z i ω) / (n : ℝ)| ≤
        (∑ i ∈ Finset.range n, |Z i ω|) / (n : ℝ) := by
      rw [abs_div, abs_of_pos hnr]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hnr.le
    have htri : ε ≤ |avg.eval ω| +
        |(∑ i ∈ Finset.range n, (Y i ω - (s i).eval ω)) / (n : ℝ)| +
        |μs - bddIntegral P (Y 0)| +
        |bddIntegral P (Y 0) - μ| +
        |(∑ i ∈ Finset.range n, Z i ω) / (n : ℝ)| := by
      have h0 : ε ≤ |(∑ i ∈ Finset.range n, X i ω) / (n : ℝ) - μ| := hωE
      rw [hdecomp] at h0
      have h1 := abs_add_le
        (avg.eval ω + (∑ i ∈ Finset.range n, (Y i ω - (s i).eval ω)) / (n : ℝ) +
          (μs - bddIntegral P (Y 0)) + (bddIntegral P (Y 0) - μ))
        ((∑ i ∈ Finset.range n, Z i ω) / (n : ℝ))
      have h2 := abs_add_le
        (avg.eval ω + (∑ i ∈ Finset.range n, (Y i ω - (s i).eval ω)) / (n : ℝ) +
          (μs - bddIntegral P (Y 0)))
        (bddIntegral P (Y 0) - μ)
      have h3 := abs_add_le
        (avg.eval ω + (∑ i ∈ Finset.range n, (Y i ω - (s i).eval ω)) / (n : ℝ))
        (μs - bddIntegral P (Y 0))
      have h4 := abs_add_le
        (avg.eval ω)
        ((∑ i ∈ Finset.range n, (Y i ω - (s i).eval ω)) / (n : ℝ))
      linarith
    have hμ1 : |μs - bddIntegral P (Y 0)| < ε / 12 := by rwa [abs_sub_comm]
    have hμ2 : |bddIntegral P (Y 0) - μ| < ε / 6 := by rwa [abs_sub_comm]
    have hboth : 2 * ε / 3 < |avg.eval ω| + (∑ i ∈ Finset.range n, |Z i ω|) / (n : ℝ) := by
      linarith
    by_cases hA : ε / 3 ≤ |avg.eval ω|
    · exact Or.inl hA
    · right
      apply hBcover
      have hZge : ε / 3 ≤ (∑ i ∈ Finset.range n, |Z i ω|) / (n : ℝ) := by linarith
      have hZmul := (le_div_iff₀ hnr).mp hZge
      linarith
  have hprob_nn : 0 ≤ P.prob E := P.prob_nonneg hEmem
  have hprob_lt : P.prob E < γ := by
    have h1 := prob_mono P hEmem (P.union_mem hAmem hBmem) hsub
    have h2 := prob_union_le P hAmem hBmem
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hprob_nn]
  exact hprob_lt

end Mo492423Proof

theorem OMA.solution : type_of% @OMA.S_mo_492423.main :=
  Mo492423Proof.wlln_main
