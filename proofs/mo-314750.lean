import OMAStatements.S_mo_314750
import Mathlib

namespace H314750
open Matrix

lemma su_submatrix {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : β ≃ α) (M : Matrix α α ℂ) (h : M ∈ specialUnitaryGroup α ℂ) :
    M.submatrix e e ∈ specialUnitaryGroup β ℂ := by
  rw [mem_specialUnitaryGroup_iff] at *
  refine ⟨?_, by rw [det_submatrix_equiv_self]; exact h.2⟩
  have h1 := h.1
  rw [mem_unitaryGroup_iff] at *
  rw [star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv,
    ← star_eq_conjTranspose, h1, submatrix_one_equiv]

lemma su_blocks {R : Type*} [Fintype R] [DecidableEq R] (U : Matrix (Fin 2) (Fin 2) ℂ)
    (h : U ∈ specialUnitaryGroup (Fin 2) ℂ) :
    fromBlocks U 0 0 (1 : Matrix R R ℂ) ∈ specialUnitaryGroup (Fin 2 ⊕ R) ℂ := by
  rw [mem_specialUnitaryGroup_iff] at *
  refine ⟨?_, by rw [det_fromBlocks_zero₂₁]; simp [h.2]⟩
  have h1 := h.1
  rw [mem_unitaryGroup_iff] at *
  rw [star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply]
  rw [star_eq_conjTranspose] at h1
  simp [h1, fromBlocks_one]

noncomputable def blk {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Fintype R]
    [DecidableEq R] (e : ι ≃ Fin 2 ⊕ R) :
    specialUnitaryGroup (Fin 2) ℂ →* specialUnitaryGroup ι ℂ where
  toFun U := ⟨(fromBlocks U.1 0 0 (1 : Matrix R R ℂ)).submatrix e e,
    su_submatrix e _ (su_blocks U.1 U.2)⟩
  map_one' := by
    apply Subtype.ext
    simp [fromBlocks_one]
  map_mul' U V := by
    apply Subtype.ext
    simp [fromBlocks_multiply]

lemma blk_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Fintype R]
    [DecidableEq R] (e : ι ≃ Fin 2 ⊕ R) (U : specialUnitaryGroup (Fin 2) ℂ) (x y : ι) :
    (blk e U).1 x y = fromBlocks U.1 0 0 (1 : Matrix R R ℂ) (e x) (e y) := rfl

lemma blk_inj {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Fintype R]
    [DecidableEq R] (e : ι ≃ Fin 2 ⊕ R) : Function.Injective (blk e) := by
  intro U V h
  apply Subtype.ext
  ext a b
  have := congrArg (fun M : specialUnitaryGroup ι ℂ =>
    M.1 (e.symm (Sum.inl a)) (e.symm (Sum.inl b))) h
  simpa [blk_apply] using this

lemma blk_emb {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Fintype R]
    [DecidableEq R] (e : ι ≃ Fin 2 ⊕ R) : Topology.IsEmbedding (blk e) := by
  have hc : Continuous (blk e) := by
    have h2 : Continuous (fun U : specialUnitaryGroup (Fin 2) ℂ => (blk e U).1) := by
      have : Continuous (fun U : specialUnitaryGroup (Fin 2) ℂ =>
          (fromBlocks U.1 0 0 (1 : Matrix R R ℂ)).submatrix e e) :=
        (Continuous.matrix_fromBlocks continuous_subtype_val continuous_const continuous_const
          continuous_const).matrix_submatrix e e
      exact this
    exact continuous_induced_rng.2 h2
  let g : specialUnitaryGroup ι ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun M => M.1.submatrix (fun a => e.symm (Sum.inl a)) (fun a => e.symm (Sum.inl a))
  have hg : Continuous g := continuous_subtype_val.matrix_submatrix _ _
  refine Topology.IsEmbedding.of_comp hc hg ?_
  have : g ∘ blk e = Subtype.val := by
    funext U
    ext a b
    simp [g, blk_apply]
  rw [this]
  exact Topology.IsEmbedding.subtypeVal

lemma blk_out {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Fintype R]
    [DecidableEq R] (e : ι ≃ Fin 2 ⊕ R) (U : specialUnitaryGroup (Fin 2) ℂ) (x y : ι)
    (hx : ∀ a, e x ≠ Sum.inl a) :
    (blk e U).1 x y = (if x = y then 1 else 0) ∧ (blk e U).1 y x = (if x = y then 1 else 0) := by
  rw [blk_apply, blk_apply]
  have hxy : x = y ↔ e x = e y := e.injective.eq_iff.symm
  simp only [hxy]
  rcases hex : e x with a | r
  · exact absurd hex (hx a)
  rcases hey : e y with b | r'
  · simp
  · by_cases hr : r = r'
    · subst hr; simp
    · simp [hr, Ne.symm hr]

def S : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
def T : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]

lemma S_mem : S ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨mem_unitaryGroup_iff.2 ?_, by simp [S, det_fin_two]⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]

lemma T_mem : T ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨mem_unitaryGroup_iff.2 ?_, by simp [T, det_fin_two]⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_two]

lemma small (n : ℕ) (hn : n < 2) : ¬ OMA.S_mo_314750.admits n := by
  rintro ⟨k, hk, ρ, hemb, hcond⟩
  have hsc : ∀ U, ∃ z : ℂ, (ρ U).1 = z • (1 : Matrix _ _ ℂ) := by
    intro U
    interval_cases n
    · refine ⟨1, ?_⟩
      have h := (mem_specialUnitaryGroup_iff.1 (ρ U).2).2
      rw [det_unique] at h
      ext x y
      rw [show x = @default _ Unique.instInhabited from Subsingleton.elim _ _,
        show y = @default _ Unique.instInhabited from Subsingleton.elim _ _, h]
      simp
    · let e : Fin 2 ≃ (Fin 1 → Fin 2) := (Equiv.funUnique (Fin 1) (Fin 2)).symm
      have he : ∀ x : Fin 1 → Fin 2, e (x 0) = x := fun x => by
        funext i; fin_cases i; rfl
      apply hcond U
      refine ⟨fun _ => ⟨(ρ U).1.submatrix e e, su_submatrix e _ (ρ U).2⟩, ?_⟩
      intro x y
      simp [he]
  have hcomm : ∀ U V : specialUnitaryGroup (Fin k) ℂ, U * V = V * U := by
    intro U V
    apply hemb.injective
    apply Subtype.ext
    rw [map_mul, map_mul]
    obtain ⟨z, hz⟩ := hsc U
    obtain ⟨w, hw⟩ := hsc V
    change (ρ U).1 * (ρ V).1 = (ρ V).1 * (ρ U).1
    rw [hz, hw]
    simp
    exact smul_comm _ _ _
  let e : Fin k ≃ Fin 2 ⊕ Fin (k - 2) :=
    (finCongr (by omega : k = 2 + (k - 2))).trans finSumFinEquiv.symm
  have h1 := hcomm (blk e ⟨S, S_mem⟩) (blk e ⟨T, T_mem⟩)
  rw [← map_mul, ← map_mul] at h1
  have h2 := blk_inj e h1
  have h3 := congrArg (fun M : specialUnitaryGroup (Fin 2) ℂ => M.1 0 1) h2
  simp [S, T] at h3
  have h4 := congrArg Complex.im h3
  norm_num at h4


lemma swap {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin n)
    (x y x' y' : Fin n → Fin 2) :
    (∏ i, A i (x i) (y i)) * (∏ i, A i (x' i) (y' i)) =
      (∏ i, A i (Function.update x j (x' j) i) (Function.update y j (y' j) i)) *
      (∏ i, A i (Function.update x' j (x j) i) (Function.update y' j (y j) i)) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i = j
  · subst h; simp [mul_comm]
  · simp [Function.update_of_ne h]

def st (n : ℕ) (a b c : Fin 2) : Fin n → Fin 2 :=
  fun i => if i.1 = 0 then a else if i.1 = 1 then b else if i.1 = 2 then c else 0

lemma st_upd0 (n : ℕ) (hn : 0 < n) (a b c d : Fin 2) :
    Function.update (st n a b c) ⟨0, hn⟩ d = st n d b c := by
  funext i
  by_cases h : i = ⟨0, hn⟩
  · subst h; simp [st]
  · rw [Function.update_of_ne h]
    have : i.1 ≠ 0 := fun h' => h (Fin.ext h')
    simp [st, this]

lemma st_ne0 (n : ℕ) (hn : 0 < n) (a b c a' b' c' : Fin 2) (h : a ≠ a') :
    st n a b c ≠ st n a' b' c' := fun h' => h (by simpa [st] using congrFun h' ⟨0, hn⟩)

lemma st_ne1 (n : ℕ) (hn : 1 < n) (a b c a' b' c' : Fin 2) (h : b ≠ b') :
    st n a b c ≠ st n a' b' c' := fun h' => h (by simpa [st] using congrFun h' ⟨1, hn⟩)

lemma st_ne2 (n : ℕ) (hn : 2 < n) (a b c a' b' c' : Fin 2) (h : c ≠ c') :
    st n a b c ≠ st n a' b' c' := fun h' => h (by simpa [st] using congrFun h' ⟨2, hn⟩)

lemma key (n : ℕ) (hn : 2 ≤ n) {R : Type*} [Fintype R] [DecidableEq R]
    (e : (Fin n → Fin 2) ≃ Fin 2 ⊕ R)
    (hep : e (st n 0 0 0) = Sum.inl 0) (heq : e (st n 0 1 0) = Sum.inl 1)
    (hout : ∀ x, x ≠ st n 0 0 0 → x ≠ st n 0 1 0 → ∀ a, e x ≠ Sum.inl a)
    (U : specialUnitaryGroup (Fin 2) ℂ) (A : Fin n → specialUnitaryGroup (Fin 2) ℂ)
    (hA : ∀ x y, (blk e U).1 x y = ∏ i, (A i).1 (x i) (y i)) :
    ∃ z : ℂ, (blk e U).1 = z • (1 : Matrix _ _ ℂ) := by
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  have hsw : ∀ a b c a' b' c' d f g d' f' g' : Fin 2,
      (blk e U).1 (st n a b c) (st n a' b' c') * (blk e U).1 (st n d f g) (st n d' f' g') =
      (blk e U).1 (st n d b c) (st n d' b' c') * (blk e U).1 (st n a f g) (st n a' f' g') := by
    intro a b c a' b' c' d f g d' f' g'
    rw [hA, hA, hA, hA, swap (fun i => (A i).1) ⟨0, h0⟩]
    have hv : ∀ a b c : Fin 2, st n a b c ⟨0, h0⟩ = a := fun a b c => by simp [st]
    simp only [hv, st_upd0]
  have hpp : (blk e U).1 (st n 0 0 0) (st n 0 0 0) = U.1 0 0 := by rw [blk_apply, hep]; simp
  have hpq : (blk e U).1 (st n 0 0 0) (st n 0 1 0) = U.1 0 1 := by
    rw [blk_apply, hep, heq]; simp
  have hqp : (blk e U).1 (st n 0 1 0) (st n 0 0 0) = U.1 1 0 := by
    rw [blk_apply, hep, heq]; simp
  have hqq : (blk e U).1 (st n 0 1 0) (st n 0 1 0) = U.1 1 1 := by rw [blk_apply, heq]; simp
  have ho1 : ∀ b c, ∀ a, e (st n 1 b c) ≠ Sum.inl a := fun b c =>
    hout _ (st_ne0 n h0 _ _ _ _ _ _ (by decide)) (st_ne0 n h0 _ _ _ _ _ _ (by decide))
  have hd1 : ∀ b c, (blk e U).1 (st n 1 b c) (st n 1 b c) = 1 := fun b c => by
    rw [(blk_out e U _ (st n 1 b c) (ho1 b c)).1]; simp
  have hU01 : U.1 0 1 = 0 := by
    have h := hsw 0 0 0 0 1 0 1 0 0 1 0 0
    rw [hpq, hd1, (blk_out e U _ (st n 1 1 0) (ho1 0 0)).1,
      if_neg (st_ne1 n h1 _ _ _ _ _ _ (by decide))] at h
    simpa using h
  have hU10 : U.1 1 0 = 0 := by
    have h := hsw 0 1 0 0 0 0 1 0 0 1 0 0
    rw [hqp, hd1, (blk_out e U _ (st n 1 1 0) (ho1 0 0)).2,
      if_neg (st_ne1 n h1 _ _ _ _ _ _ (by decide))] at h
    simpa using h
  have hUd : U.1 0 0 = U.1 1 1 := by
    have h := hsw 0 0 0 0 0 0 1 1 0 1 1 0
    rw [hpp, hd1, hd1, hqq] at h
    simpa using h
  have hdet := (mem_specialUnitaryGroup_iff.1 U.2).2
  rw [det_fin_two, hU01, ← hUd] at hdet
  have hsq : (U.1 0 0 - 1) * (U.1 0 0 + 1) = 0 := by linear_combination hdet
  rcases mul_eq_zero.1 hsq with h | h
  · have hU00 : U.1 0 0 = 1 := by linear_combination h
    have hU : U = 1 := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hU00, hU01, hU10, ← hUd]
    refine ⟨1, ?_⟩
    rw [hU, map_one]
    simp
  · exfalso
    have hU00 : U.1 0 0 = -1 := by linear_combination h
    rcases Nat.lt_or_ge 2 n with h2 | h2
    · have ho2 : ∀ a, e (st n 0 0 1) ≠ Sum.inl a :=
        hout _ (st_ne2 n h2 _ _ _ _ _ _ (by decide)) (st_ne2 n h2 _ _ _ _ _ _ (by decide))
      have h := hsw 0 0 0 0 0 0 1 0 1 1 0 1
      rw [hpp, hd1, hd1, (blk_out e U _ (st n 0 0 1) ho2).1, hU00] at h
      norm_num at h
    · have hn2 : n = 2 := by omega
      subst hn2
      have hv0 : ∀ a b c : Fin 2, st 2 a b c 0 = a := fun a b c => by simp [st]
      have hv1 : ∀ a b c : Fin 2, st 2 a b c 1 = b := fun a b c => by simp [st]
      have e1 := hA (st 2 0 0 0) (st 2 0 0 0)
      have e4 := hA (st 2 1 1 0) (st 2 1 1 0)
      have e5 := hA (st 2 0 0 0) (st 2 1 0 0)
      have e6 := hA (st 2 0 0 0) (st 2 0 1 0)
      rw [Fin.prod_univ_two] at e1 e4 e5 e6
      simp only [hv0, hv1] at e1 e4 e5 e6
      rw [hpp, hU00] at e1
      rw [hd1] at e4
      rw [(blk_out e U _ (st 2 0 0 0) (ho1 0 0)).2,
        if_neg (st_ne0 2 h0 _ _ _ _ _ _ (by decide))] at e5
      rw [hpq, hU01] at e6
      have dα := (mem_specialUnitaryGroup_iff.1 (A 0).2).2
      have dβ := (mem_specialUnitaryGroup_iff.1 (A 1).2).2
      rw [det_fin_two] at dα dβ
      have hb : (A 1).1 0 0 ≠ 0 := by
        intro hz; rw [hz] at e1; norm_num at e1
      have ha : (A 0).1 0 0 ≠ 0 := by
        intro hz; rw [hz] at e1; norm_num at e1
      have ha01 : (A 0).1 0 1 = 0 := by
        rcases mul_eq_zero.1 e5.symm with hz | hz
        · exact hz
        · exact absurd hz hb
      have hb01 : (A 1).1 0 1 = 0 := by
        rcases mul_eq_zero.1 e6.symm with hz | hz
        · exact absurd hz ha
        · exact hz
      rw [ha01] at dα
      rw [hb01] at dβ
      have hfin : ((A 0).1 0 0 * (A 1).1 0 0) * ((A 0).1 1 1 * (A 1).1 1 1) =
          ((A 0).1 0 0 * (A 0).1 1 1 - 0 * (A 0).1 1 0) *
          ((A 1).1 0 0 * (A 1).1 1 1 - 0 * (A 1).1 1 0) := by ring
      rw [← e1, ← e4, dα, dβ] at hfin
      norm_num at hfin

theorem big (n : ℕ) (hn : 2 ≤ n) : OMA.S_mo_314750.admits n := by
  classical
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  let j : Fin 2 → (Fin n → Fin 2) := ![st n 0 0 0, st n 0 1 0]
  have hne : st n 0 0 0 ≠ st n 0 1 0 := st_ne1 n h1 _ _ _ _ _ _ (by decide)
  have hj : Function.Injective j := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp [j] at h ⊢
    · exact hne h
    · exact hne h.symm
  let e0 : Fin 2 ⊕ ↥(Set.range j)ᶜ ≃ (Fin n → Fin 2) :=
    ((Equiv.ofInjective j hj).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range j))
  have he0 : ∀ a, e0 (Sum.inl a) = j a := fun a => by simp [e0]
  refine ⟨2, le_refl _, blk e0.symm, blk_emb _, ?_⟩
  rintro U ⟨A, hA⟩
  refine key n hn e0.symm ?_ ?_ ?_ U A hA
  · rw [Equiv.symm_apply_eq, he0]; rfl
  · rw [Equiv.symm_apply_eq, he0]; rfl
  · intro x hx1 hx2 a hxa
    rw [Equiv.symm_apply_eq, he0] at hxa
    fin_cases a
    · exact hx1 hxa
    · exact hx2 hxa

theorem sol : ∀ n : ℕ, OMA.S_mo_314750.admits n ↔ 2 ≤ n := by
  intro n
  constructor
  · intro h
    by_contra hlt
    exact small n (by omega) h
  · exact big n

end H314750

theorem OMA.solution : type_of% @OMA.S_mo_314750.main := H314750.sol
