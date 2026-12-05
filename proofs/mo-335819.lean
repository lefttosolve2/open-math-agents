import OMAStatements.S_mo_335819
import Mathlib

namespace OMA.S_mo_335819

theorem key {n : ℕ} {k : ℕ} (p : Program n k) : ∃ (Z : Finset (Fin n)) (v : ℝ), Z.card ≤ k ∧
    ∀ (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ),
      (∀ i ∈ Z, u i = 0 ∧ ∀ j, M i j = 0) → p.run M u = v := by
  induction p with
  | stop value => exact ⟨∅, value, by simp, fun M u _ => rfl⟩
  | ask q next ih =>
    cases q with
    | component i =>
      obtain ⟨Z, v, hZ, h⟩ := ih (0 : ℝ)
      refine ⟨insert i Z, v, (Finset.card_insert_le i Z).trans (Nat.succ_le_succ hZ),
        fun M u hMu => ?_⟩
      have h0 : reply M u (Query.component i) = (0 : ℝ) :=
        (hMu i (Finset.mem_insert_self i Z)).1
      have h1 := congrArg (fun a => (next a).run M u) h0
      exact h1.trans (h M u (fun j hj => hMu j (Finset.mem_insert_of_mem hj)))
    | entry i j =>
      obtain ⟨Z, v, hZ, h⟩ := ih (0 : ℝ)
      refine ⟨insert i Z, v, (Finset.card_insert_le i Z).trans (Nat.succ_le_succ hZ),
        fun M u hMu => ?_⟩
      have h0 : reply M u (Query.entry i j) = (0 : ℝ) :=
        (hMu i (Finset.mem_insert_self i Z)).2 j
      have h1 := congrArg (fun a => (next a).run M u) h0
      exact h1.trans (h M u (fun j hj => hMu j (Finset.mem_insert_of_mem hj)))
    | rowSupport i =>
      obtain ⟨Z, v, hZ, h⟩ := ih (∅ : Finset (Fin n))
      refine ⟨insert i Z, v, (Finset.card_insert_le i Z).trans (Nat.succ_le_succ hZ),
        fun M u hMu => ?_⟩
      have hrow : ∀ j, M i j = 0 := (hMu i (Finset.mem_insert_self i Z)).2
      have h0 : reply M u (Query.rowSupport i) = (∅ : Finset (Fin n)) := by
        simp [reply, hrow]
        rfl
      have h1 := congrArg (fun a => (next a).run M u) h0
      exact h1.trans (h M u (fun j hj => hMu j (Finset.mem_insert_of_mem hj)))

theorem finrank_eig (n : ℕ) (S : Finset (Fin n)) :
    Module.finrank ℝ (Module.End.eigenspace
      (Matrix.toLin' (Matrix.diagonal (fun i : Fin n => if i ∈ S then (1 : ℝ) else 0))) 1) =
      S.card := by
  have hmem : ∀ x : Fin n → ℝ, x ∈ Module.End.eigenspace
      (Matrix.toLin' (Matrix.diagonal (fun i : Fin n => if i ∈ S then (1 : ℝ) else 0))) 1 ↔
      ∀ i, i ∉ S → x i = 0 := by
    intro x
    rw [Module.End.mem_eigenspace_iff, one_smul, Matrix.toLin'_apply]
    constructor
    · intro h i hi
      have h1 := congrFun h i
      rw [Matrix.mulVec_diagonal, if_neg hi, zero_mul] at h1
      exact h1.symm
    · intro h
      funext i
      rw [Matrix.mulVec_diagonal]
      by_cases hi : i ∈ S
      · rw [if_pos hi, one_mul]
      · rw [if_neg hi, zero_mul, h i hi]
  let e : (Module.End.eigenspace
      (Matrix.toLin' (Matrix.diagonal (fun i : Fin n => if i ∈ S then (1 : ℝ) else 0))) 1)
      ≃ₗ[ℝ] (S → ℝ) :=
    { toFun := fun x i => x.1 i
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl
      invFun := fun y => ⟨fun i => if h : i ∈ S then y ⟨i, h⟩ else 0,
        (hmem _).mpr (fun i hi => dif_neg hi)⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ S
        · simp [hi]
        · simp [hi, (hmem x.1).mp x.2 i hi]
      right_inv := fun y => by
        funext i
        simp }
  rw [LinearEquiv.finrank_eq e, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

end OMA.S_mo_335819

open OMA.S_mo_335819 in
theorem OMA.solution : type_of% @OMA.S_mo_335819.main := by
  intro n m hm hmn p
  obtain ⟨Z, v, hZ, hrun⟩ := key p
  have hcard : m ≤ (Zᶜ).card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos]
    omega
  obtain ⟨i0, hi0⟩ := hSne
  have hSZ : ∀ i ∈ Z, i ∉ S := fun i hi hiS => (Finset.mem_compl.mp (hSsub hiS)) hi
  obtain ⟨c, hc0, hcv⟩ : ∃ c : ℝ, 0 < c ∧ c ≠ v := by
    by_cases h : v = 1
    · exact ⟨2, by norm_num, by rw [h]; norm_num⟩
    · exact ⟨1, by norm_num, fun h' => h h'.symm⟩
  have hu0 : (fun i : Fin n => if i = i0 then c else 0) i0 = c := by simp
  refine ⟨Matrix.diagonal (fun i : Fin n => if i ∈ S then (1 : ℝ) else 0),
    fun i => if i = i0 then c else 0, Matrix.isSymm_diagonal _, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have ha' : i = a := by
      by_contra hne
      exact ha (Matrix.diagonal_apply_ne _ hne)
    have hb' : i = b := by
      by_contra hne
      exact hb (Matrix.diagonal_apply_ne _ hne)
    rw [← ha', ← hb']
  · intro h
    have h1 : (fun i : Fin n => if i = i0 then c else 0) i0 = 0 := congrFun h i0
    exact hc0.ne' (hu0.symm.trans h1)
  · funext i
    rw [Matrix.mulVec_diagonal]
    by_cases hi : i = i0
    · subst hi
      simp [hi0]
    · simp [hi]
  · exact (finrank_eig n S).trans hScard
  · have hv : p.run (Matrix.diagonal (fun i : Fin n => if i ∈ S then (1 : ℝ) else 0))
        (fun i => if i = i0 then c else 0) = v := by
      apply hrun
      intro i hi
      have hiS := hSZ i hi
      refine ⟨?_, fun j => ?_⟩
      · have hne : i ≠ i0 := fun h => hiS (h ▸ hi0)
        simp [hne]
      · by_cases hij : i = j
        · subst hij
          simp [hiS]
        · exact Matrix.diagonal_apply_ne _ hij
    rw [hv]
    rintro ⟨⟨j, hj⟩, hub⟩
    have h1 : c ≤ v := hub ⟨i0, hu0⟩
    replace hj : (if j = i0 then c else 0) = v := hj
    by_cases hji : j = i0
    · rw [if_pos hji] at hj
      exact hcv hj
    · rw [if_neg hji] at hj
      linarith
