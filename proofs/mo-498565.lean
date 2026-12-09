import OMAStatements.S_mo_498565
import Mathlib

open Equiv OMA.S_mo_498565

def OMA.chk {n : ℕ} : List (Fin n) → List (Fin n) → ℕ → Bool
  | x :: xs, y :: ys, i => (x.val != i) && (x != y) && OMA.chk xs ys (i+1)
  | _, _, _ => true

theorem OMA.chk_iff {n : ℕ} : ∀ (l s : List (Fin n)) (k : ℕ), l.length = s.length →
    (OMA.chk l s k = true ↔ ∀ j (h1 : j < l.length) (h2 : j < s.length),
      (l[j]).val ≠ k + j ∧ l[j] ≠ s[j]) := by
  intro l
  induction l with
  | nil => intro s k _; simp [OMA.chk]
  | cons x xs ih =>
    intro s k hlen
    cases s with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [OMA.chk, Bool.and_eq_true, bne_iff_ne, ne_eq]
      rw [ih ys (k+1) hlen]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩ j hj1 hj2
        cases j with
        | zero => simpa using ⟨h1, h2⟩
        | succ j =>
          have := h3 j (by simpa using hj1) (by simpa using hj2)
          simp only [List.getElem_cons_succ]
          constructor
          · intro h; apply this.1; omega
          · exact this.2
      · intro h
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · have := (h 0 (by simp) (by simp)).1; simpa using this
        · have := (h 0 (by simp) (by simp)).2; simpa using this
        · intro j hj1 hj2
          have := h (j+1) (by simpa using hj1) (by simpa using hj2)
          simp only [List.getElem_cons_succ] at this
          constructor
          · intro h'; apply this.1; omega
          · exact this.2

theorem OMA.chk_ofFn {n : ℕ} (τ σ : Perm (Fin n)) :
    OMA.chk (List.ofFn τ) (List.ofFn σ) 0 = true ↔ ∀ i, τ i ≠ i ∧ τ i ≠ σ i := by
  rw [OMA.chk_iff _ _ 0 (by simp)]
  constructor
  · intro h i
    have := h i.val (by simp) (by simp)
    simp only [List.getElem_ofFn, Nat.zero_add] at this
    refine ⟨fun h' => this.1 ?_, this.2⟩
    rw [h']
  · intro h j h1 h2
    simp only [List.length_ofFn] at h1
    have := h ⟨j, h1⟩
    simp only [List.getElem_ofFn, Nat.zero_add]
    refine ⟨fun h' => this.1 (Fin.ext h'), this.2⟩

theorem OMA.extCount_eq_list (n : ℕ) (σ : Perm (Fin n)) (s : List (Fin n))
    (hs : List.ofFn σ = s) :
    extCount n σ = ((List.finRange n).permutations'.filter (fun l => OMA.chk l s 0)).length := by
  subst hs
  have hnd : ((List.finRange n).permutations'.filter (fun l => OMA.chk l (List.ofFn σ) 0)).Nodup :=
    List.Nodup.filter _ ((List.permutations_perm_permutations' _).nodup_iff.1
      (List.nodup_permutations _ (List.nodup_finRange n)))
  rw [← List.toFinset_card_of_nodup hnd]
  unfold extCount
  let e : Perm (Fin n) ↪ List (Fin n) :=
    ⟨fun τ => List.ofFn τ, fun a b h => Equiv.ext (fun i => congrFun (List.ofFn_injective h) i)⟩
  rw [← Finset.card_map e]
  congr 1
  ext l
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
    List.mem_filter, List.mem_permutations']
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨?_, (OMA.chk_ofFn τ σ).2 hτ⟩
    change List.Perm (List.ofFn τ) (List.finRange n)
    rw [List.ofFn_eq_map]
    exact τ.map_finRange_perm
  · rintro ⟨hp, hc⟩
    have hlen : l.length = n := by simpa using hp.length_eq
    have hnodup : l.Nodup := hp.nodup_iff.2 (List.nodup_finRange n)
    let f : Fin n → Fin n := fun i => l[i.val]'(by rw [hlen]; exact i.2)
    have hf : Function.Injective f := by
      intro a b hab
      have := (List.Nodup.getElem_inj_iff hnodup).1 hab
      exact Fin.ext this
    let τ : Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
    have hτl : List.ofFn τ = l := by
      apply List.ext_getElem
      · simp [hlen]
      · intro j h1 h2
        simp [τ, f]
    refine ⟨τ, ?_, hτl⟩
    rw [← OMA.chk_ofFn, hτl]
    exact hc

theorem OMA.extCount_conj (n : ℕ) (σ π : Perm (Fin n)) :
    extCount n (π * σ * π⁻¹) = extCount n σ := by
  unfold extCount
  symm
  apply Finset.card_equiv (MulAut.conj π).toEquiv
  intro τ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  show (∀ i, τ i ≠ i ∧ τ i ≠ σ i) ↔ ∀ i, (π * τ * π⁻¹) i ≠ i ∧ (π * τ * π⁻¹) i ≠ (π * σ * π⁻¹) i
  constructor
  · intro h i
    obtain ⟨j, rfl⟩ := π.surjective i
    have hj : π⁻¹ (π j) = j := by simp
    simp only [Perm.mul_apply, hj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    exact h j
  · intro h j
    have := h (π j)
    have hj : π⁻¹ (π j) = j := by simp
    simp only [Perm.mul_apply, hj, ne_eq, EmbeddingLike.apply_eq_iff_eq] at this
    exact this

theorem OMA.extCount_of_cycleType {n : ℕ} {σ ρ : Perm (Fin n)} (h : σ.cycleType = ρ.cycleType) :
    extCount n σ = extCount n ρ := by
  obtain ⟨π, hπ⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr h)
  rw [← hπ, OMA.extCount_conj]


def OMA.r8 : Perm (Fin 8) := swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4 * swap 4 5 * swap 5 6 * swap 6 7
def OMA.r62 : Perm (Fin 8) := swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4 * swap 4 5 * swap 6 7
def OMA.r53 : Perm (Fin 8) := swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4 * swap 5 6 * swap 6 7
def OMA.r44 : Perm (Fin 8) := swap 0 1 * swap 1 2 * swap 2 3 * swap 4 5 * swap 5 6 * swap 6 7
def OMA.r422 : Perm (Fin 8) := swap 0 1 * swap 1 2 * swap 2 3 * swap 4 5 * swap 6 7
def OMA.r332 : Perm (Fin 8) := swap 0 1 * swap 1 2 * swap 3 4 * swap 4 5 * swap 6 7
def OMA.r2222 : Perm (Fin 8) := swap 0 1 * swap 2 3 * swap 4 5 * swap 6 7
def OMA.r7 : Perm (Fin 7) := swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4 * swap 4 5 * swap 5 6
def OMA.r52 : Perm (Fin 7) := swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4 * swap 5 6
def OMA.r43 : Perm (Fin 7) := swap 0 1 * swap 1 2 * swap 2 3 * swap 4 5 * swap 5 6
def OMA.r322 : Perm (Fin 7) := swap 0 1 * swap 1 2 * swap 3 4 * swap 5 6

set_option maxRecDepth 100000 in
theorem OMA.cnt_r8 : extCount 8 OMA.r8 = 4738 := by
  rw [OMA.extCount_eq_list 8 OMA.r8 [1, 2, 3, 4, 5, 6, 7, 0] (by decide +kernel)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.cnt_r62 : extCount 8 OMA.r62 = 4740 := by
  rw [OMA.extCount_eq_list 8 OMA.r62 [1, 2, 3, 4, 5, 0, 7, 6] (by decide +kernel)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.cnt_r53 : extCount 8 OMA.r53 = 4738 := by
  rw [OMA.extCount_eq_list 8 OMA.r53 [1, 2, 3, 4, 0, 6, 7, 5] (by decide +kernel)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.cnt_r44 : extCount 8 OMA.r44 = 4740 := by
  rw [OMA.extCount_eq_list 8 OMA.r44 [1, 2, 3, 0, 5, 6, 7, 4] (by decide +kernel)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.cnt_r422 : extCount 8 OMA.r422 = 4744 := by
  rw [OMA.extCount_eq_list 8 OMA.r422 [1, 2, 3, 0, 5, 4, 7, 6] (by decide +kernel)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.cnt_r332 : extCount 8 OMA.r332 = 4740 := by
  rw [OMA.extCount_eq_list 8 OMA.r332 [1, 2, 0, 4, 5, 3, 7, 6] (by decide +kernel)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.cnt_r2222 : extCount 8 OMA.r2222 = 4752 := by
  rw [OMA.extCount_eq_list 8 OMA.r2222 [1, 0, 3, 2, 5, 4, 7, 6] (by decide +kernel)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.cnt_r7 : extCount 7 OMA.r7 = 579 := by
  rw [OMA.extCount_eq_list 7 OMA.r7 [1, 2, 3, 4, 5, 6, 0] (by decide +kernel)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.cnt_r52 : extCount 7 OMA.r52 = 580 := by
  rw [OMA.extCount_eq_list 7 OMA.r52 [1, 2, 3, 4, 0, 6, 5] (by decide +kernel)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.cnt_r43 : extCount 7 OMA.r43 = 578 := by
  rw [OMA.extCount_eq_list 7 OMA.r43 [1, 2, 3, 0, 5, 6, 4] (by decide +kernel)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.cnt_r322 : extCount 7 OMA.r322 = 580 := by
  rw [OMA.extCount_eq_list 7 OMA.r322 [1, 2, 0, 4, 3, 6, 5] (by decide +kernel)]
  decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.ct_r8 : OMA.r8.cycleType = {8} := by decide +kernel
set_option maxRecDepth 100000 in
theorem OMA.ct_r62 : OMA.r62.cycleType = {6, 2} := by decide +kernel
set_option maxRecDepth 100000 in
theorem OMA.ct_r53 : OMA.r53.cycleType = {5, 3} := by decide +kernel
set_option maxRecDepth 100000 in
theorem OMA.ct_r44 : OMA.r44.cycleType = {4, 4} := by decide +kernel
set_option maxRecDepth 100000 in
theorem OMA.ct_r422 : OMA.r422.cycleType = {4, 2, 2} := by decide +kernel
set_option maxRecDepth 100000 in
theorem OMA.ct_r332 : OMA.r332.cycleType = {3, 3, 2} := by decide +kernel
set_option maxRecDepth 100000 in
theorem OMA.ct_r2222 : OMA.r2222.cycleType = {2, 2, 2, 2} := by decide +kernel
set_option maxRecDepth 100000 in
theorem OMA.ct_r7 : OMA.r7.cycleType = {7} := by decide +kernel
set_option maxRecDepth 100000 in
theorem OMA.ct_r52 : OMA.r52.cycleType = {5, 2} := by decide +kernel
set_option maxRecDepth 100000 in
theorem OMA.ct_r43 : OMA.r43.cycleType = {4, 3} := by decide +kernel
set_option maxRecDepth 100000 in
theorem OMA.ct_r322 : OMA.r322.cycleType = {3, 2, 2} := by decide +kernel

theorem OMA.der_r8 : ∀ i, OMA.r8 i ≠ i := by decide +kernel
theorem OMA.der_r2222 : ∀ i, OMA.r2222 i ≠ i := by decide +kernel

theorem OMA.ct_der {n : ℕ} (σ : Perm (Fin n)) (hσ : ∀ i, σ i ≠ i) : σ.cycleType.sum = n := by
  rw [Perm.sum_cycleType]
  have : σ.support = Finset.univ := by
    ext x
    simp [Perm.mem_support, hσ x]
  rw [this, Finset.card_univ, Fintype.card_fin]

theorem OMA.ms8 (c : Multiset ℕ) (h2 : ∀ a ∈ c, 2 ≤ a) (hs : c.sum = 8) :
    c = {8} ∨ c = {6, 2} ∨ c = {5, 3} ∨ c = {4, 4} ∨ c = {4, 2, 2} ∨ c = {3, 3, 2} ∨
      c = {2, 2, 2, 2} := by
  obtain ⟨l, rfl⟩ : ∃ l : List ℕ, (l : Multiset ℕ) = c := Quotient.exists_rep c
  simp only [Multiset.mem_coe, Multiset.sum_coe] at h2 hs
  match l, h2, hs with
  | [], _, hs => simp at hs
  | [a], _, hs =>
    simp at hs
    subst hs
    decide
  | [a, b], h2, hs =>
    simp at h2 hs
    have ha : a ≤ 6 := by omega
    have hb : b ≤ 6 := by omega
    obtain ⟨ha2, hb2⟩ := h2
    interval_cases a <;> interval_cases b <;> first | omega | decide
  | [a, b, c], h2, hs =>
    simp at h2 hs
    obtain ⟨ha2, hb2, hc2⟩ := h2
    have ha : a ≤ 4 := by omega
    have hb : b ≤ 4 := by omega
    have hc : c ≤ 4 := by omega
    interval_cases a <;> interval_cases b <;> interval_cases c <;> first | omega | decide
  | [a, b, c, d], h2, hs =>
    simp at h2 hs
    obtain ⟨ha2, hb2, hc2, hd2⟩ := h2
    obtain rfl : a = 2 := by omega
    obtain rfl : b = 2 := by omega
    obtain rfl : c = 2 := by omega
    obtain rfl : d = 2 := by omega
    decide
  | a :: b :: c :: d :: e :: l, h2, hs =>
    simp at h2 hs
    omega

theorem OMA.ms7 (c : Multiset ℕ) (h2 : ∀ a ∈ c, 2 ≤ a) (hs : c.sum = 7) :
    c = {7} ∨ c = {5, 2} ∨ c = {4, 3} ∨ c = {3, 2, 2} := by
  obtain ⟨l, rfl⟩ : ∃ l : List ℕ, (l : Multiset ℕ) = c := Quotient.exists_rep c
  simp only [Multiset.mem_coe, Multiset.sum_coe] at h2 hs
  match l, h2, hs with
  | [], _, hs => simp at hs
  | [a], _, hs =>
    simp at hs
    subst hs
    decide
  | [a, b], h2, hs =>
    simp at h2 hs
    have ha : a ≤ 5 := by omega
    have hb : b ≤ 5 := by omega
    obtain ⟨ha2, hb2⟩ := h2
    interval_cases a <;> interval_cases b <;> first | omega | decide
  | [a, b, c], h2, hs =>
    simp at h2 hs
    obtain ⟨ha2, hb2, hc2⟩ := h2
    have ha : a ≤ 3 := by omega
    have hb : b ≤ 3 := by omega
    have hc : c ≤ 3 := by omega
    interval_cases a <;> interval_cases b <;> interval_cases c <;> first | omega | decide
  | a :: b :: c :: d :: l, h2, hs =>
    simp at h2 hs
    omega

theorem OMA.bound8 (σ : Perm (Fin 8)) (hσ : ∀ i, σ i ≠ i) :
    4738 ≤ extCount 8 σ ∧ extCount 8 σ ≤ 4752 := by
  have hs := OMA.ct_der σ hσ
  have h2 : ∀ a ∈ σ.cycleType, 2 ≤ a := fun a ha => Perm.two_le_of_mem_cycleType ha
  rcases OMA.ms8 _ h2 hs with h | h | h | h | h | h | h
  · rw [OMA.extCount_of_cycleType (h.trans OMA.ct_r8.symm), OMA.cnt_r8]; constructor <;> norm_num
  · rw [OMA.extCount_of_cycleType (h.trans OMA.ct_r62.symm), OMA.cnt_r62]; constructor <;> norm_num
  · rw [OMA.extCount_of_cycleType (h.trans OMA.ct_r53.symm), OMA.cnt_r53]; constructor <;> norm_num
  · rw [OMA.extCount_of_cycleType (h.trans OMA.ct_r44.symm), OMA.cnt_r44]; constructor <;> norm_num
  · rw [OMA.extCount_of_cycleType (h.trans OMA.ct_r422.symm), OMA.cnt_r422]; constructor <;> norm_num
  · rw [OMA.extCount_of_cycleType (h.trans OMA.ct_r332.symm), OMA.cnt_r332]; constructor <;> norm_num
  · rw [OMA.extCount_of_cycleType (h.trans OMA.ct_r2222.symm), OMA.cnt_r2222]; constructor <;> norm_num

theorem OMA.bound7 (σ : Perm (Fin 7)) (hσ : ∀ i, σ i ≠ i) : 578 ≤ extCount 7 σ := by
  have hs := OMA.ct_der σ hσ
  have h2 : ∀ a ∈ σ.cycleType, 2 ≤ a := fun a ha => Perm.two_le_of_mem_cycleType ha
  rcases OMA.ms7 _ h2 hs with h | h | h | h
  · rw [OMA.extCount_of_cycleType (h.trans OMA.ct_r7.symm), OMA.cnt_r7]; norm_num
  · rw [OMA.extCount_of_cycleType (h.trans OMA.ct_r52.symm), OMA.cnt_r52]; norm_num
  · rw [OMA.extCount_of_cycleType (h.trans OMA.ct_r43.symm), OMA.cnt_r43]
  · rw [OMA.extCount_of_cycleType (h.trans OMA.ct_r322.symm), OMA.cnt_r322]; norm_num

theorem OMA.solution : type_of% @OMA.S_mo_498565.main := by
  refine ⟨⟨⟨OMA.r2222, OMA.der_r2222, OMA.cnt_r2222⟩, ?_⟩,
    ⟨⟨OMA.r8, OMA.der_r8, OMA.cnt_r8⟩, ?_⟩, ?_, ?_, ?_⟩
  · rintro m ⟨σ, hσ, rfl⟩
    exact (OMA.bound8 σ hσ).2
  · rintro m ⟨σ, hσ, rfl⟩
    exact (OMA.bound8 σ hσ).1
  · intro σ _ h
    rw [OMA.extCount_of_cycleType (h.trans OMA.ct_r2222.symm), OMA.cnt_r2222]
  · intro σ _ h
    rcases h with h | h
    · rw [OMA.extCount_of_cycleType (h.trans OMA.ct_r8.symm), OMA.cnt_r8]
    · rw [OMA.extCount_of_cycleType (h.trans OMA.ct_r53.symm), OMA.cnt_r53]
  · intro σ τ _ _ hσ hτ
    have e1 : extCount 7 σ = 578 := by
      rw [OMA.extCount_of_cycleType (hσ.trans OMA.ct_r43.symm), OMA.cnt_r43]
    have e2 : extCount 7 τ = 579 := by
      rw [OMA.extCount_of_cycleType (hτ.trans OMA.ct_r7.symm), OMA.cnt_r7]
    refine ⟨fun ρ hρ => ?_, by omega⟩
    rw [e1]
    exact OMA.bound7 ρ hρ
