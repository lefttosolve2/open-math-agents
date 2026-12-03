import OMAStatements.S_mo_292971
import Mathlib

namespace Mo292971

open OMA.S_mo_292971

theorem split_sub_merged (m n r : ℕ) {ι : Type*} (P : Set (ι → ℂ)) :
    Split m n r P ⊆ Merged m n r P := by
  rintro T ⟨x, y, v, hv, hT⟩
  exact ⟨fun a i j => x a i * y a j, v, hv, hT⟩

theorem sum_reindex (r q : ℕ) (F : Fin r × Fin q → ℂ) :
    ∑ c : Fin (r * q), F (finProdFinEquiv.symm c) = ∑ a : Fin r, ∑ b : Fin q, F (a, b) := by
  rw [Fintype.sum_equiv finProdFinEquiv.symm (fun c => F (finProdFinEquiv.symm c)) F
    (fun c => rfl), Fintype.sum_prod_type]

theorem merged_sub_split (m n r : ℕ) {ι : Type*} (P : Set (ι → ℂ)) :
    Merged m n r P ⊆ Split m n (r * min m n) P := by
  rintro T ⟨M, v, hv, hT⟩
  rcases le_total m n with hmn | hnm
  · refine ⟨fun c i => if (i : ℕ) = ((finProdFinEquiv.symm c).2 : ℕ) then 1 else 0,
      fun c j => M (finProdFinEquiv.symm c).1
        ⟨(finProdFinEquiv.symm c).2,
          lt_of_lt_of_le (finProdFinEquiv.symm c).2.2 (min_le_left m n)⟩ j,
      fun c => v (finProdFinEquiv.symm c).1, fun c => hv _, ?_⟩
    intro i j k
    rw [hT i j k]
    symm
    refine (sum_reindex r (min m n) (fun ab => ((if (i : ℕ) = (ab.2 : ℕ) then (1 : ℂ) else 0) *
      M ab.1 ⟨ab.2, lt_of_lt_of_le ab.2.2 (min_le_left m n)⟩ j) * v ab.1 k)).trans ?_
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_eq_single
      (⟨i.val, lt_of_lt_of_le i.2 (le_min (le_refl m) hmn)⟩ : Fin (min m n))]
    · simp
    · intro b _ hb
      have hne : (i : ℕ) ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · refine ⟨fun c i => M (finProdFinEquiv.symm c).1 i
        ⟨(finProdFinEquiv.symm c).2,
          lt_of_lt_of_le (finProdFinEquiv.symm c).2.2 (min_le_right m n)⟩,
      fun c j => if (j : ℕ) = ((finProdFinEquiv.symm c).2 : ℕ) then 1 else 0,
      fun c => v (finProdFinEquiv.symm c).1, fun c => hv _, ?_⟩
    intro i j k
    rw [hT i j k]
    symm
    refine (sum_reindex r (min m n) (fun ab =>
      (M ab.1 i ⟨ab.2, lt_of_lt_of_le ab.2.2 (min_le_right m n)⟩ *
        (if (j : ℕ) = (ab.2 : ℕ) then (1 : ℂ) else 0)) * v ab.1 k)).trans ?_
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_eq_single
      (⟨j.val, lt_of_lt_of_le j.2 (le_min hnm (le_refl n))⟩ : Fin (min m n))]
    · simp
    · intro b _ hb
      have hne : (j : ℕ) ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem merged_zero (m n : ℕ) {ι : Type*} (P : Set (ι → ℂ)) (T : Fin m → Fin n → ι → ℂ)
    (hT : T ∈ Merged m n 0 P) : T = 0 := by
  obtain ⟨M, v, _, h⟩ := hT
  funext i j k
  rw [h i j k]
  simp

theorem det_zero_of_factor (r : ℕ) (X : Matrix (Fin (r + 1)) (Fin r) ℂ)
    (Y : Matrix (Fin r) (Fin (r + 1)) ℂ) : (X * Y).det = 0 := by
  by_contra h
  have hu : IsUnit (X * Y) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  have h1 := Matrix.rank_of_isUnit (X * Y) hu
  have h2 := Matrix.rank_mul_le_left X Y
  have h3 := Matrix.rank_le_card_width X
  simp only [Fintype.card_fin] at h1 h3
  omega

theorem one_atom {s : ℕ} (d : Fin s → ℕ) :
    (fun _ => 1 : ((t : Fin s) → Fin (d t)) → ℂ) ∈ atoms d :=
  ⟨fun _ _ => 1, fun k => by simp⟩

theorem partE (m n s : ℕ) (hm : 0 < m) (hn : 0 < n) (d : Fin s → ℕ) (hd : ∀ j, 0 < d j) :
    ∃ T ∈ Split m n 1 (atoms d), T ∉ closure (Merged m n 0 (atoms d)) := by
  refine ⟨fun _ _ _ => 1, ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ => one_atom d,
    fun i j k => by simp⟩, ?_⟩
  intro hmem
  have hsub : closure (Merged m n 0 (atoms d)) ⊆ {0} :=
    closure_minimal (fun T hT => merged_zero m n _ T hT) isClosed_singleton
  have h0 : (fun _ _ _ => 1 : Fin m → Fin n → ((t : Fin s) → Fin (d t)) → ℂ) = 0 := hsub hmem
  have h1 := congrFun (congrFun (congrFun h0 ⟨0, hm⟩) ⟨0, hn⟩) (fun t => ⟨0, hd t⟩)
  exact one_ne_zero h1

theorem partF (m n s : ℕ) (d : Fin s → ℕ) (hd : ∀ j, 0 < d j) :
    ∃ T ∈ Merged m n 1 (atoms d), ∀ r < min m n, T ∉ closure (Split m n r (atoms d)) := by
  refine ⟨fun i j _ => if (i : ℕ) = (j : ℕ) then 1 else 0,
    ⟨fun _ i j => if (i : ℕ) = (j : ℕ) then 1 else 0, fun _ _ => 1, fun _ => one_atom d,
      fun i j k => by simp⟩, ?_⟩
  intro r hr hmem
  have hrm : r + 1 ≤ m := le_trans (Nat.succ_le_of_lt hr) (min_le_left m n)
  have hrn : r + 1 ≤ n := le_trans (Nat.succ_le_of_lt hr) (min_le_right m n)
  have hcont : Continuous (fun T' : Fin m → Fin n → ((t : Fin s) → Fin (d t)) → ℂ =>
      Matrix.det (Matrix.of fun (a b : Fin (r + 1)) =>
        T' ⟨a, lt_of_lt_of_le a.2 hrm⟩ ⟨b, lt_of_lt_of_le b.2 hrn⟩ (fun t => ⟨0, hd t⟩))) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro a b
    exact (continuous_apply (fun t => (⟨0, hd t⟩ : Fin (d t)))).comp
      ((continuous_apply _).comp (continuous_apply _))
  have hzero : Split m n r (atoms d) ⊆ {T' | Matrix.det (Matrix.of fun (a b : Fin (r + 1)) =>
      T' ⟨a, lt_of_lt_of_le a.2 hrm⟩ ⟨b, lt_of_lt_of_le b.2 hrn⟩ (fun t => ⟨0, hd t⟩)) = 0} := by
    rintro T' ⟨x, y, v, _, hT'⟩
    have e : (Matrix.of fun (a b : Fin (r + 1)) =>
        T' ⟨a, lt_of_lt_of_le a.2 hrm⟩ ⟨b, lt_of_lt_of_le b.2 hrn⟩ (fun t => ⟨0, hd t⟩))
        = (Matrix.of fun (a : Fin (r + 1)) (c : Fin r) =>
            x c ⟨a, lt_of_lt_of_le a.2 hrm⟩ * v c (fun t => ⟨0, hd t⟩))
          * (Matrix.of fun (c : Fin r) (b : Fin (r + 1)) => y c ⟨b, lt_of_lt_of_le b.2 hrn⟩) := by
      ext a b
      rw [Matrix.mul_apply]
      simp only [Matrix.of_apply]
      rw [hT']
      refine Finset.sum_congr rfl (fun c _ => ?_)
      ring
    show Matrix.det _ = 0
    rw [e]
    exact det_zero_of_factor r _ _
  have h0 := closure_minimal hzero (isClosed_eq hcont continuous_const) hmem
  have h1 : Matrix.det (Matrix.of fun (a b : Fin (r + 1)) =>
      if (a : ℕ) = (b : ℕ) then (1 : ℂ) else 0) = 1 := by
    have e1 : (Matrix.of fun (a b : Fin (r + 1)) => if (a : ℕ) = (b : ℕ) then (1 : ℂ) else 0)
        = 1 := by
      ext a b
      simp [Matrix.one_apply, Fin.ext_iff]
    rw [e1, Matrix.det_one]
  have h2 : Matrix.det (Matrix.of fun (a b : Fin (r + 1)) =>
      if (a : ℕ) = (b : ℕ) then (1 : ℂ) else 0) = 0 := h0
  rw [h1] at h2
  exact one_ne_zero h2

end Mo292971

theorem OMA.solution : type_of% @OMA.S_mo_292971.main := fun m n s hm hn d hd => ⟨fun r => ⟨Mo292971.split_sub_merged m n r _, Mo292971.merged_sub_split m n r _,
  closure_mono (Mo292971.split_sub_merged m n r _), closure_mono (Mo292971.merged_sub_split m n r _)⟩,
  Mo292971.partE m n s hm hn d hd, Mo292971.partF m n s d hd⟩
