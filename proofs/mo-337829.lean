import OMAStatements.S_mo_337829

namespace FreeLieCounterexample

open OMA.S_mo_337829 Module

lemma span_words (n : ℕ) : Submodule.span ℚ (words ℚ n) = ⊤ := by
  let S := Submodule.span ℚ (words ℚ n)
  have word_mem (l : List (Fin n)) (j : Fin n) : word ℚ l j ∈ S :=
    Submodule.subset_span ⟨(l, j), rfl⟩
  have gen_closed (i : Fin n) (x : FreeLieAlgebra ℚ (Fin n)) (hx : x ∈ S) :
      ⁅FreeLieAlgebra.of ℚ i, x⁆ ∈ S := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨l, j⟩, rfl⟩ := hx
      exact word_mem (i :: l) j
    | zero => simp
    | add x y hx hy ihx ihy => simpa only [lie_add] using S.add_mem ihx ihy
    | smul c x hx ih => simpa only [lie_smul] using S.smul_mem c ih
  have word_closed (l : List (Fin n)) (j : Fin n) (y : FreeLieAlgebra ℚ (Fin n))
      (hy : y ∈ S) : ⁅word ℚ l j, y⁆ ∈ S := by
    induction l generalizing y with
    | nil => exact gen_closed j y hy
    | cons i l ih =>
      change ⁅⁅FreeLieAlgebra.of ℚ i, word ℚ l j⁆, y⁆ ∈ S
      rw [lie_lie]
      exact S.sub_mem (gen_closed i _ (ih y hy)) (ih _ (gen_closed i y hy))
  let L : LieSubalgebra ℚ (FreeLieAlgebra ℚ (Fin n)) :=
    { toSubmodule := S
      lie_mem' := by
        intro x y hx hy
        change x ∈ S at hx
        change y ∈ S at hy
        change ⁅x, y⁆ ∈ S
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨⟨l, j⟩, rfl⟩ := hx
          exact word_closed l j y hy
        | zero => simp
        | add x z hx hz ihx ihz => simpa only [add_lie] using S.add_mem ihx ihz
        | smul c x hx ih => simpa only [smul_lie] using S.smul_mem c ih }
  let F := FreeLieAlgebra.lift ℚ (fun j => (⟨FreeLieAlgebra.of ℚ j, word_mem [] j⟩ : L))
  have hF : L.incl.comp F = LieHom.id := by
    apply FreeLieAlgebra.hom_ext
    intro j
    simp [F]
  apply top_unique
  intro x _
  have hx : (F x : FreeLieAlgebra ℚ (Fin n)) = x :=
    DFunLike.congr_fun hF x
  exact hx ▸ (F x).property

abbrev LQ := FreeLieAlgebra ℚ (Fin 3)
abbrev Mat := Matrix (Fin 5) (Fin 5) ℚ

instance : LieRing Mat := LieRing.ofAssociativeRing
instance : LieAlgebra ℚ Mat := LieAlgebra.ofAssociativeAlgebra

def gen (p : Fin 5 → Fin 3) (g : Fin 3) : Mat :=
  fun i j => if i.val + 1 = j.val ∧ p i = g then 1 else 0

lemma gen_mul (p : Fin 5 → Fin 3) (g : Fin 3) (M : Mat) (i j : Fin 5) :
    (gen p g * M) i j = if i.val < 4 ∧ p i = g then M (i + 1) j else 0 := by
  fin_cases i <;> simp [gen, Matrix.mul_apply, Fin.sum_univ_succ]

lemma mul_gen (p : Fin 5 → Fin 3) (g : Fin 3) (M : Mat) (i j : Fin 5) :
    (M * gen p g) i j = if 0 < j.val ∧ p (j - 1) = g then M i (j - 1) else 0 := by
  fin_cases j <;> simp [gen, Matrix.mul_apply, Fin.sum_univ_succ]

noncomputable def coefficient (p : Fin 5 → Fin 3) : LQ →ₗ[ℚ] ℚ :=
  (Matrix.entryLinearMap ℚ ℚ 0 4).comp (FreeLieAlgebra.lift ℚ (gen p)).toLinearMap

def pathEntry (p : Fin 5 → Fin 3) : List (Fin 3) → Fin 3 → Fin 5 → Fin 5 → ℚ
  | [], g, i, j => gen p g i j
  | a :: rest, g, i, j =>
    (if i.val < 4 ∧ p i = a then pathEntry p rest g (i + 1) j else 0) -
    (if 0 < j.val ∧ p (j - 1) = a then pathEntry p rest g i (j - 1) else 0)

lemma eval_entry (p : Fin 5 → Fin 3) (l : List (Fin 3)) (g : Fin 3) (i j : Fin 5) :
    FreeLieAlgebra.lift ℚ (gen p) (word ℚ l g) i j = pathEntry p l g i j := by
  induction l generalizing i j with
  | nil => simp [word, pathEntry]
  | cons a l ih =>
    simp only [word, LieHom.map_lie, FreeLieAlgebra.lift_of_apply, pathEntry,
      Ring.lie_def, Matrix.sub_apply, gen_mul, mul_gen, ih]

lemma coeff_word (p : Fin 5 → Fin 3) (l : List (Fin 3)) (g : Fin 3) :
    coefficient p (word ℚ l g) = pathEntry p l g 0 4 :=
  eval_entry p l g 0 4

lemma entry_zero (p : Fin 5 → Fin 3) (l : List (Fin 3)) (g : Fin 3) (i j : Fin 5)
    (h : i.val + l.length + 1 ≠ j.val) : pathEntry p l g i j = 0 := by
  induction l generalizing i j with
  | nil =>
    change i.val + 1 ≠ j.val at h
    simp [pathEntry, gen, h]
  | cons a l ih =>
    simp only [pathEntry]
    have left : (if i.val < 4 ∧ p i = a then pathEntry p l g (i + 1) j else 0) = 0 := by
      split
      · rename_i hp
        apply ih
        have hv : (i + 1).val = i.val + 1 := by
          rw [Fin.val_add]; exact Nat.mod_eq_of_lt (by omega)
        simp only [List.length_cons] at h
        omega
      · rfl
    have right : (if 0 < j.val ∧ p (j - 1) = a then pathEntry p l g i (j - 1) else 0) = 0 := by
      split
      · rename_i hp
        apply ih
        have hv : (j - 1).val = j.val - 1 := by
          fin_cases j <;> first | (exfalso; exact (Nat.lt_irrefl 0) hp.1) | rfl
        simp only [List.length_cons] at h
        omega
      · rfl
    rw [left, right, sub_zero]

noncomputable def triple : Fin 3 → LQ :=
  ![word ℚ [0, 0, 1] 2, word ℚ [1, 0, 0] 2, word ℚ [2, 0, 0] 1]

def path (i : Fin 3) : Fin 5 → Fin 3 :=
  ![![0, 1, 2, 0, 0], ![0, 2, 0, 1, 0], ![0, 1, 0, 2, 0]] i

lemma triple_eval (i j : Fin 3) :
    coefficient (path i) (triple j) = if i = j then (![(-2 : ℚ), 2, 2] i) else 0 := by
  fin_cases j <;> change coefficient (path i) (word ℚ _ _) = _ <;> rw [coeff_word] <;>
    fin_cases i <;> decide +kernel

lemma triple_independent : LinearIndependent ℚ triple := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrArg (coefficient (path i)) hg
  simp only [map_sum, map_smul, map_zero, triple_eval] at h
  fin_cases i <;> simp at h <;> simpa using h

def evenRationals : Submodule ℤ ℚ := Submodule.span ℤ {(2 : ℚ)}

def eligible : Set LQ := {v ∈ words ℚ 3 | coefficient (path 0) v ∈ evenRationals}

lemma triple_eligible (j : Fin 3) : triple j ∈ eligible := by
  constructor
  · fin_cases j
    · exact ⟨([0, 0, 1], 2), rfl⟩
    · exact ⟨([1, 0, 0], 2), rfl⟩
    · exact ⟨([2, 0, 0], 1), rfl⟩
  · change coefficient (path 0) (triple j) ∈ evenRationals
    rw [triple_eval]
    fin_cases j
    · exact Submodule.mem_span_singleton.mpr ⟨-1, by decide +kernel⟩
    · exact Submodule.mem_span_singleton.mpr ⟨0, by decide +kernel⟩
    · exact Submodule.mem_span_singleton.mpr ⟨0, by decide +kernel⟩

noncomputable def oddWord : LQ := word ℚ [0, 2, 0] 1
noncomputable def secondOddWord : LQ := word ℚ [0, 1, 0] 2

lemma odd_relations :
    secondOddWord - oddWord = triple 0 ∧
      secondOddWord + oddWord = triple 1 + triple 2 := by
  let a : LQ := FreeLieAlgebra.of ℚ 0
  let b : LQ := FreeLieAlgebra.of ℚ 1
  let c : LQ := FreeLieAlgebra.of ℚ 2
  change ⁅a, ⁅b, ⁅a, c⁆⁆⁆ - ⁅a, ⁅c, ⁅a, b⁆⁆⁆ = ⁅a, ⁅a, ⁅b, c⁆⁆⁆ ∧
    ⁅a, ⁅b, ⁅a, c⁆⁆⁆ + ⁅a, ⁅c, ⁅a, b⁆⁆⁆ = ⁅b, ⁅a, ⁅a, c⁆⁆⁆ + ⁅c, ⁅a, ⁅a, b⁆⁆⁆
  constructor
  · rw [← lie_sub, leibniz_lie a b c, ← lie_skew c ⁅a, b⁆]
    congr 1
    abel
  · rw [leibniz_lie a b ⁅a, c⁆, leibniz_lie a c ⁅a, b⁆]
    rw [← lie_skew ⁅a, b⁆ ⁅a, c⁆]
    abel

lemma odd_in_span :
    oddWord ∈ Submodule.span ℚ eligible ∧ secondOddWord ∈ Submodule.span ℚ eligible := by
  let S := Submodule.span ℚ eligible
  have ha (i) : triple i ∈ S := Submodule.subset_span (triple_eligible i)
  have hsum : secondOddWord + oddWord ∈ S := odd_relations.2 ▸ S.add_mem (ha 1) (ha 2)
  have hdiff : secondOddWord - oddWord ∈ S := odd_relations.1 ▸ ha 0
  constructor
  · convert S.smul_mem (1 / 2 : ℚ) (S.sub_mem hsum hdiff) using 1
    module
  · convert S.smul_mem (1 / 2 : ℚ) (S.add_mem hsum hdiff) using 1
    module

lemma short_path_cases (a b c g : Fin 3) :
    let x := pathEntry (path 0) [a, b, c] g 0 4
    x = 0 ∨ x = -2 ∨ x = 2 ∨
    (a, b, c, g) = (0, 2, 0, 1) ∨ (a, b, c, g) = (0, 2, 1, 0) ∨
    (a, b, c, g) = (0, 1, 0, 2) ∨ (a, b, c, g) = (0, 1, 2, 0) := by
  revert a b c g
  decide +kernel

lemma word_eligible_or_exception (l : List (Fin 3)) (g : Fin 3) :
    word ℚ l g ∈ eligible ∨ word ℚ l g = oddWord ∨ word ℚ l g = -oddWord ∨
      word ℚ l g = secondOddWord ∨ word ℚ l g = -secondOddWord := by
  have hw : word ℚ l g ∈ words ℚ 3 := ⟨(l, g), rfl⟩
  by_cases h : l.length = 3
  · obtain ⟨a, b, c, rfl⟩ : ∃ a b c, l = [a, b, c] := by
      cases l with
      | nil => simp at h
      | cons a l =>
        cases l with
        | nil => simp at h
        | cons b l =>
          cases l with
          | nil => simp at h
          | cons c l =>
            simp at h
            exact ⟨a, b, c, by simp [h]⟩
    have pair_swap (a b c g : Fin 3) :
        word ℚ [a, b, c] g = -word ℚ [a, b, g] c := by
      change ⁅FreeLieAlgebra.of ℚ a, ⁅FreeLieAlgebra.of ℚ b,
        ⁅FreeLieAlgebra.of ℚ c, FreeLieAlgebra.of ℚ g⁆⁆⁆ = _
      rw [← lie_skew (FreeLieAlgebra.of ℚ c) (FreeLieAlgebra.of ℚ g), lie_neg, lie_neg]
      rfl
    rcases short_path_cases a b c g with h₀ | h₀ | h₀ | h₀ | h₀ | h₀ | h₀
    · exact Or.inl ⟨hw, by rw [coeff_word, h₀]; exact Submodule.zero_mem _⟩
    · exact Or.inl ⟨hw, by
        rw [coeff_word, h₀]
        exact Submodule.mem_span_singleton.mpr ⟨-1, by norm_num⟩⟩
    · exact Or.inl ⟨hw, by
        rw [coeff_word, h₀]
        exact Submodule.mem_span_singleton_self _⟩
    all_goals simp only [Prod.mk.injEq] at h₀
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h₀
      exact Or.inr (Or.inl rfl)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h₀
      exact Or.inr (Or.inr (Or.inl (pair_swap 0 2 1 0)))
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h₀
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h₀
      exact Or.inr (Or.inr (Or.inr (Or.inr (pair_swap 0 1 2 0))))
  · left
    refine ⟨hw, ?_⟩
    rw [coeff_word, entry_zero _ _ _ _ _ (by change 0 + l.length + 1 ≠ 4; omega)]
    exact Submodule.zero_mem _

lemma span_eligible : ⊤ ≤ Submodule.span ℚ eligible := by
  rw [← span_words 3]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨l, g⟩, rfl⟩
  change word ℚ l g ∈ Submodule.span ℚ eligible
  rcases word_eligible_or_exception l g with he | hd | hd | hd | hd
  · exact Submodule.subset_span he
  · exact hd.symm ▸ odd_in_span.1
  · exact hd.symm ▸ Submodule.neg_mem _ odd_in_span.1
  · exact hd.symm ▸ odd_in_span.2
  · exact hd.symm ▸ Submodule.neg_mem _ odd_in_span.2

lemma rationalize_word (l : List (Fin 3)) (g : Fin 3) :
    rationalize 3 (word ℤ l g) = word ℚ l g := by
  induction l with
  | nil => exact FreeLieAlgebra.lift_of_apply (R := ℤ) (FreeLieAlgebra.of ℚ) g
  | cons a l ih =>
    rw [word, LieHom.map_lie, ih, word]
    congr 1
    exact FreeLieAlgebra.lift_of_apply (R := ℤ) (FreeLieAlgebra.of ℚ) a

end FreeLieCounterexample

open OMA.S_mo_337829 FreeLieCounterexample Module in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337829.main) := by
  intro h
  have hincl : Set.range triple ⊆ eligible := by rintro _ ⟨i, rfl⟩; exact triple_eligible i
  let B := Basis.extendLe triple_independent.linearIndepOn_id hincl span_eligible
  have hB i : B i ∈ eligible :=
    Basis.extendLe_subset triple_independent.linearIndepOn_id hincl span_eligible ⟨i, rfl⟩
  obtain ⟨C, hC⟩ := h 3 _ B (fun i => (hB i).1)
  let T := ((coefficient (path 0)).restrictScalars ℤ).comp (rationalize 3).toLinearMap
  have hspan : Submodule.span ℤ (Set.range C) ≤ evenRationals.comap T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change coefficient (path 0) (rationalize 3 (C i)) ∈ evenRationals
    rw [hC]
    exact (hB i).2
  have hodd : word ℤ [0, 2, 0] 1 ∈ Submodule.span ℤ (Set.range C) := by
    rw [C.span_eq]
    trivial
  have hm := hspan hodd
  change coefficient (path 0) (rationalize 3 (word ℤ [0, 2, 0] 1)) ∈ evenRationals at hm
  rw [rationalize_word, coeff_word] at hm
  have hv : pathEntry (path 0) [0, 2, 0] 1 0 4 = 1 := by decide +kernel
  rw [hv] at hm
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp hm
  rw [zsmul_eq_mul] at hz
  have hz' : z * 2 = 1 := by exact_mod_cast hz
  omega
