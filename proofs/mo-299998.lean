import OMAStatements.S_mo_299998

namespace OMA.X_mo_299998

variable {K : Type} [Field K] {n : ℕ}

def vec (s : Σ i : Fin n, (Fin i.val → K)) : Fin n → K :=
  fun j => if h : j.val < s.1.val then s.2 ⟨j.val, h⟩ else if j = s.1 then 1 else 0

lemma vec_self (s : Σ i : Fin n, (Fin i.val → K)) : vec s s.1 = 1 := by simp [vec]

lemma vec_ne (s : Σ i : Fin n, (Fin i.val → K)) : vec s ≠ 0 := fun h => by
  have := congrFun h s.1
  rw [vec_self] at this
  exact one_ne_zero this

lemma vec_gt (s : Σ i : Fin n, (Fin i.val → K)) (j : Fin n) (h : s.1 < j) : vec s j = 0 := by
  have h1 : ¬ j.val < s.1.val := by have := Fin.lt_def.mp h; omega
  have h2 : j ≠ s.1 := ne_of_gt h
  simp [vec, h1, h2]

lemma vec_lt (s : Σ i : Fin n, (Fin i.val → K)) (j : Fin n) (h : j.val < s.1.val) :
    vec s j = s.2 ⟨j.val, h⟩ := by simp [vec, h]

noncomputable def toP (s : Σ i : Fin n, (Fin i.val → K)) : Projectivization K (Fin n → K) :=
  Projectivization.mk K (vec s) (vec_ne s)

lemma toP_inj : Function.Injective (toP (K := K) (n := n)) := by
  intro s t h
  rw [toP, toP, Projectivization.mk_eq_mk_iff] at h
  obtain ⟨a, ha⟩ := h
  have hidx : s.1 = t.1 := by
    rcases lt_trichotomy s.1 t.1 with hlt | heq | hgt
    · exfalso
      have := congrFun ha t.1
      simp [Units.smul_def, vec_self, vec_gt s t.1 hlt] at this
    · exact heq
    · exfalso
      have := congrFun ha s.1
      simp [Units.smul_def, vec_self, vec_gt t s.1 hgt] at this
  obtain ⟨i, v⟩ := s
  obtain ⟨i', v'⟩ := t
  simp only at hidx
  subst hidx
  have ha1 : (a : K) = 1 := by
    have := congrFun ha i
    have e1 := vec_self (⟨i, v⟩ : Σ i : Fin n, (Fin i.val → K))
    have e2 := vec_self (⟨i, v'⟩ : Σ i : Fin n, (Fin i.val → K))
    simp only at e1 e2
    simpa [Units.smul_def, e1, e2] using this
  rw [Sigma.mk.injEq]
  refine ⟨rfl, heq_of_eq ?_⟩
  funext j
  have := congrFun ha ⟨j.val, lt_trans j.2 i.2⟩
  have e1 := vec_lt (⟨i, v⟩ : Σ i : Fin n, (Fin i.val → K)) ⟨j.val, lt_trans j.2 i.2⟩ j.2
  have e2 := vec_lt (⟨i, v'⟩ : Σ i : Fin n, (Fin i.val → K)) ⟨j.val, lt_trans j.2 i.2⟩ j.2
  simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, ha1, one_mul] at this
  rw [e1, e2] at this
  exact this.symm

lemma toP_surj : Function.Surjective (toP (K := K) (n := n)) := by
  intro p
  induction p using Projectivization.ind with
  | h w hw =>
  classical
  have hne : (Finset.univ.filter (fun j => w j ≠ 0)).Nonempty := by
    by_contra hemp
    apply hw
    funext j
    by_contra hj
    have hj' : w j ≠ 0 := hj
    exact hemp ⟨j, by simp [hj']⟩
  obtain ⟨i, hi⟩ : ∃ i, i = (Finset.univ.filter (fun j => w j ≠ 0)).max' hne := ⟨_, rfl⟩
  have hwi : w i ≠ 0 := by
    have := Finset.max'_mem _ hne
    rw [← hi] at this
    exact (Finset.mem_filter.mp this).2
  have hmax : ∀ j, i < j → w j = 0 := by
    intro j hj
    by_contra hne'
    have := Finset.le_max' (Finset.univ.filter (fun j => w j ≠ 0)) j (by simp [hne'])
    rw [← hi] at this
    exact absurd hj (not_lt.mpr this)
  refine ⟨⟨i, fun j => w ⟨j.val, lt_trans j.2 i.2⟩ / w i⟩, ?_⟩
  rw [toP, Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (w i)⁻¹ (inv_ne_zero hwi), ?_⟩
  funext j
  simp only [Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul]
  rcases lt_trichotomy j i with hlt | heq | hgt
  · rw [vec_lt _ j (Fin.lt_def.mp hlt)]
    simp only
    rw [div_eq_inv_mul]
  · subst heq
    have e1 := vec_self (⟨j, fun k => w ⟨k.val, lt_trans k.2 j.2⟩ / w j⟩ : Σ i : Fin n, (Fin i.val → K))
    simp only at e1
    rw [e1]
    exact inv_mul_cancel₀ hwi
  · rw [vec_gt _ j hgt, hmax j hgt, mul_zero]

noncomputable def equiv (K : Type) [Field K] (n : ℕ) :
    (Σ i : Fin n, (Fin i.val → K)) ≃ Projectivization K (Fin n → K) :=
  Equiv.ofBijective toP ⟨toP_inj, toP_surj⟩

end OMA.X_mo_299998

open OMA.X_mo_299998 in
theorem OMA.solution : type_of% @OMA.S_mo_299998.main := by
  refine ⟨fun K _ n => ⟨equiv K n⟩, ?_, ?_⟩
  · intro K _ _ n
    classical
    rw [← Nat.card_congr (equiv K n), Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp
  · intro n
    simp [Finset.card_powersetCard]
