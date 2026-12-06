import OMAStatements.S_mo_299998
import Mathlib

namespace OMA.Aux299998

variable {K : Type} [Field K] {n : ℕ}

def g (x : Σ i : Fin n, (Fin i.val → K)) : Fin n → K :=
  fun j => if h : j.val < x.1.val then x.2 ⟨j.val, h⟩ else if j = x.1 then 1 else 0

theorem g_self (x : Σ i : Fin n, (Fin i.val → K)) : g x x.1 = 1 := by
  unfold g
  simp

theorem g_gt (x : Σ i : Fin n, (Fin i.val → K)) (j : Fin n) (h : x.1.val < j.val) :
    g x j = 0 := by
  unfold g
  rw [dif_neg (by omega), if_neg (by
    intro e
    rw [e] at h
    exact lt_irrefl _ h)]

theorem g_lt (x : Σ i : Fin n, (Fin i.val → K)) (j : Fin n) (h : j.val < x.1.val) :
    g x j = x.2 ⟨j.val, h⟩ := by
  unfold g
  rw [dif_pos h]

theorem g_ne (x : Σ i : Fin n, (Fin i.val → K)) : g x ≠ 0 := by
  intro h
  have h1 := congrFun h x.1
  rw [g_self] at h1
  exact one_ne_zero h1

theorem inj : Function.Injective
    (fun x : (Σ i : Fin n, (Fin i.val → K)) => Projectivization.mk K (g x) (g_ne x)) := by
  rintro ⟨i, w⟩ ⟨i', w'⟩ h
  have h' : Projectivization.mk K (g ⟨i, w⟩) (g_ne _) =
      Projectivization.mk K (g ⟨i', w'⟩) (g_ne _) := h
  rw [Projectivization.mk_eq_mk_iff] at h'
  obtain ⟨c, hc⟩ := h'
  have hii : i = i' := by
    apply Fin.ext
    rcases lt_trichotomy i.val i'.val with hlt | heq | hgt
    · exfalso
      have h1 := congrFun hc i'
      rw [Pi.smul_apply, g_self ⟨i', w'⟩, g_gt ⟨i, w⟩ i' hlt, Units.smul_def, smul_eq_mul,
        mul_one] at h1
      exact c.ne_zero h1
    · exact heq
    · exfalso
      have h1 := congrFun hc i
      rw [Pi.smul_apply, g_self ⟨i, w⟩, g_gt ⟨i', w'⟩ i hgt, smul_zero] at h1
      exact zero_ne_one h1
  subst hii
  have hc1 : (c : K) = 1 := by
    have h1 := congrFun hc i
    rw [Pi.smul_apply, g_self ⟨i, w'⟩, g_self ⟨i, w⟩, Units.smul_def, smul_eq_mul, mul_one] at h1
    exact h1
  have hw : w = w' := by
    funext j
    have h1 := congrFun hc ⟨j.val, lt_trans j.2 i.2⟩
    rw [Pi.smul_apply, g_lt ⟨i, w'⟩ _ j.2, g_lt ⟨i, w⟩ _ j.2, Units.smul_def, hc1, one_smul] at h1
    exact h1.symm
  rw [hw]

theorem surj : Function.Surjective
    (fun x : (Σ i : Fin n, (Fin i.val → K)) => Projectivization.mk K (g x) (g_ne x)) := by
  intro p
  induction p using Projectivization.ind with
  | h v hv =>
    classical
    have hne : (Finset.univ.filter fun j : Fin n => v j ≠ 0).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hv
      funext j
      by_contra hj
      have hmem : j ∈ (Finset.univ.filter fun j : Fin n => v j ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty _ hmem
    obtain ⟨i, hi⟩ : ∃ i, i = (Finset.univ.filter fun j : Fin n => v j ≠ 0).max' hne := ⟨_, rfl⟩
    have hvi : v i ≠ 0 := by
      rw [hi]
      exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
    have hmax : ∀ j : Fin n, i.val < j.val → v j = 0 := by
      intro j hj
      by_contra hne'
      have h2 := Finset.le_max' (Finset.univ.filter fun j : Fin n => v j ≠ 0) j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩)
      rw [← hi] at h2
      exact absurd hj (not_lt.mpr (Fin.le_def.mp h2))
    refine ⟨⟨i, fun j => v ⟨j.val, lt_trans j.2 i.2⟩ / v i⟩, ?_⟩
    show Projectivization.mk K (g (⟨i, fun j => v ⟨j.val, lt_trans j.2 i.2⟩ / v i⟩ :
      Σ i : Fin n, (Fin i.val → K))) (g_ne _) = Projectivization.mk K v hv
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (v i)⁻¹ (inv_ne_zero hvi), ?_⟩
    funext j
    rw [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul]
    rcases lt_trichotomy j.val i.val with hlt | heq | hgt
    · rw [g_lt _ j hlt]
      exact (div_eq_inv_mul _ _).symm
    · have hji : j = i := Fin.ext heq
      rw [hji, g_self (⟨i, fun j => v ⟨j.val, lt_trans j.2 i.2⟩ / v i⟩ :
        Σ i : Fin n, (Fin i.val → K))]
      exact inv_mul_cancel₀ hvi
    · rw [g_gt _ j hgt, hmax j hgt, mul_zero]

end OMA.Aux299998

theorem OMA.solution : type_of% @OMA.S_mo_299998.main := by
  refine ⟨fun K _ n => ⟨Equiv.ofBijective _ ⟨OMA.Aux299998.inj, OMA.Aux299998.surj⟩⟩, ?_, ?_⟩
  · intro K _ _ n
    rw [Projectivization.card_of_finrank K (Fin n → K) (Module.finrank_fin_fun K),
      Nat.card_eq_fintype_card]
    exact (Fin.sum_univ_eq_sum_range (fun i => Fintype.card K ^ i) n).symm
  · intro n
    simp [Finset.card_powersetCard]
