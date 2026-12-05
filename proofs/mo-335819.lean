import OMAStatements.S_mo_335819
import Mathlib

open OMA.S_mo_335819
open scoped Matrix

namespace OMA.Mo335819

noncomputable def diag {n : ℕ} (s : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => if i ∈ s then 1 else 2)

noncomputable def used {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    {k : ℕ} → Program n k → Finset (Fin n)
  | _, .stop _ => ∅
  | _, .ask q next =>
    let t := used M u (next (reply M u q))
    match q with
    | .component i => insert i t
    | .entry i j => if i = j then insert i t else t
    | .rowSupport _ => t

lemma used_card {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ)
    (p : Program n k) : (used M u p).card ≤ k := by
  induction p with
  | stop => simp [used]
  | @ask k q next ih =>
    have h := ih (reply M u q)
    cases q with
    | component i => exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ h)
    | entry i j =>
      by_cases e : i = j
      · simpa [used, e] using (Finset.card_insert_le i (used M u (next (reply M u (.entry i j))))).trans (Nat.succ_le_succ h)
      · simp only [used, e, if_false]; omega
    | rowSupport i => exact h.trans (Nat.le_succ _)

lemma diag_support {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    (Finset.univ.filter (fun j => diag s i j ≠ 0)) = {i} := by
  classical
  ext j
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Finset.mem_singleton]
  by_cases h : i = j
  · subst j
    by_cases hs : i ∈ s <;> simp [diag, hs]
  · simp [diag, h, Ne.symm h]

lemma run_agree {n k : ℕ} (s t : Finset (Fin n)) (u v : Fin n → ℝ)
    (p : Program n k)
    (hs : ∀ i ∈ used (diag s) u p, (i ∈ s ↔ i ∈ t))
    (hu : ∀ i ∈ used (diag s) u p, u i = v i) :
    p.run (diag s) u = p.run (diag t) v := by
  induction p with
  | stop => rfl
  | ask q next ih =>
    let r := used (diag s) u (next (reply (diag s) u q))
    have hr : r ⊆ used (diag s) u (.ask q next) := by
      cases q with
      | component i => exact Finset.subset_insert _ _
      | entry i j =>
        by_cases e : i = j <;> simp only [used, e, if_true, if_false]
        · exact Finset.subset_insert _ _
        · exact Finset.Subset.rfl
      | rowSupport => exact Finset.Subset.rfl
    have he : reply (diag s) u q = reply (diag t) v q := by
      cases q with
      | component i => exact hu i (by simp [used])
      | entry i j =>
        by_cases e : i = j
        · subst j
          have hh := hs i (by simp [used])
          change diag s i i = diag t i i
          simp [diag, hh]
        · change diag s i j = diag t i j
          simp [diag, e]
      | rowSupport i =>
        change (Finset.univ.filter _) = (Finset.univ.filter _)
        rw [diag_support, diag_support]
    simp only [Program.run]
    rw [← he]
    exact ih _ (fun i hi => hs i (hr hi)) (fun i hi => hu i (hr hi))

lemma mem_eig {n : ℕ} (s : Finset (Fin n)) (u : Fin n → ℝ) :
    u ∈ Module.End.eigenspace (diag s).toLin' 1 ↔ ∀ i, i ∉ s → u i = 0 := by
  rw [Module.End.mem_eigenspace_iff]
  change Matrix.mulVec (diag s) u = (1 : ℝ) • u ↔ _
  simp only [one_smul, funext_iff, diag, Matrix.mulVec_diagonal]
  constructor
  · intro h i hi
    have hh := h i
    simp [hi] at hh
    linarith
  · intro h i
    by_cases hi : i ∈ s
    · simp [hi]
    · simp [hi, h i hi]

noncomputable def eigEquiv {n : ℕ} (s : Finset (Fin n)) :
    Module.End.eigenspace (diag s).toLin' 1 ≃ₗ[ℝ] (s → ℝ) := by
  classical
  let extend : (s → ℝ) → Module.End.eigenspace (diag s).toLin' 1 := fun v =>
    ⟨fun i => if hi : i ∈ s then v ⟨i, hi⟩ else 0,
      (mem_eig s _).2 (by intro i hi; exact dif_neg hi)⟩
  refine {
    toFun := fun u i => u.1 i
    invFun := extend
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
    left_inv := ?_
    right_inv := ?_ }
  · intro u
    apply Subtype.ext
    funext i
    change (if hi : i ∈ s then u.1 i else 0) = u.1 i
    by_cases hi : i ∈ s
    · simp [hi]
    · simp [hi, (mem_eig s _).1 u.2 i hi]
  · intro v
    funext i
    change (if hi : (i : Fin n) ∈ s then v ⟨i, hi⟩ else 0) = v i
    rw [dif_pos i.property]

lemma valid {n : ℕ} (s : Finset (Fin n)) (u : Fin n → ℝ)
    (hu : ∀ i, i ∉ s → u i = 0) :
    (diag s).IsSymm ∧ (∀ i, (Finset.univ.filter (fun j => diag s i j ≠ 0)).card ≤ 1) ∧
    Matrix.mulVec (diag s) u = u ∧ Module.finrank ℝ (Module.End.eigenspace (diag s).toLin' 1) = s.card := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Matrix.isSymm_diagonal _
  · intro i; simp [diag_support]
  · simpa [Module.End.mem_eigenspace_iff] using (mem_eig s u).2 hu
  · rw [(eigEquiv s).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

end OMA.Mo335819

open OMA.Mo335819

theorem OMA.solution : type_of% @OMA.S_mo_335819.main := by
  classical
  intro n m h₂ hmn p
  let a : Fin n := ⟨0, by omega⟩
  let u : Fin n → ℝ := fun i => if i = a then 1 else 0
  let r := used (diag {a}) u p
  have hr : r.card ≤ n-m := used_card _ _ _
  let free := Finset.univ \ insert a r
  have hf : m-1 ≤ free.card := by
    have hh := Finset.card_insert_le a r
    have hc : free.card = n - (insert a r).card := by simp [free, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    omega
  obtain ⟨b, hb, hbc⟩ := Finset.exists_subset_card_eq hf
  have hnot (i : Fin n) (hi : i ∈ b) : i ≠ a ∧ i ∉ r := by
    have hh := hb hi
    simpa [free] using hh
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < b.card by omega)
  let s := insert a b
  have hc : s.card = m := by
    have ha : a ∉ b := fun h => (hnot a h).1 rfl
    simp [s, Finset.card_insert_of_notMem ha, hbc]; omega
  let v : Fin n → ℝ := fun i => if i = j then 2 else u i
  have hs : ∀ i ∈ r, (i ∈ ({a} : Finset (Fin n)) ↔ i ∈ s) := by
    intro i hi
    have hn : i ∉ b := fun hh => (hnot i hh).2 hi
    simp [s, hn]
  have hru := run_agree {a} s u u p hs (fun _ _ => rfl)
  have hrv := run_agree {a} s u v p hs (by
    intro i hi
    have hn : i ≠ j := fun e => (hnot j hj).2 (e ▸ hi)
    simp [v, hn])
  have hua : u a = 1 := by simp [u]
  have hva : v a = 1 := by simp [v, (hnot j hj).1.symm, hua]
  have hnu : u ≠ 0 := by intro h; have := congrFun h a; simp [hua] at this
  have hnv : v ≠ 0 := by intro h; have := congrFun h a; simp [hva] at this
  have ha : a ∈ s := Finset.mem_insert_self _ _
  have hjs : j ∈ s := Finset.mem_insert_of_mem hj
  obtain ⟨sym, sparse, eu, dim⟩ := valid s u (by
    intro i hi
    have hn : i ≠ a := fun e => hi (e.symm ▸ ha)
    simp [u, hn])
  obtain ⟨_, _, ev, _⟩ := valid s v (by
    intro i hi
    have hn : i ≠ a := fun e => hi (e.symm ▸ ha)
    have hn' : i ≠ j := fun e => hi (e.symm ▸ hjs)
    simp [v, u, hn, hn'])
  by_cases h : IsGreatest (Set.range u) (p.run (diag s) u)
  · refine ⟨diag s, v, sym, sparse, hnv, ev, dim.trans hc, ?_⟩
    intro hv
    have hle : p.run (diag s) u ≤ 1 := by
      obtain ⟨i, hi⟩ := h.1
      rw [← hi]
      by_cases hh : i = a <;> simp [u, hh]
    have hge : 2 ≤ p.run (diag s) v := hv.2 (show 2 ∈ Set.range v from ⟨j, by simp [v]⟩)
    rw [← hrv, hru] at hge
    linarith
  · exact ⟨diag s, u, sym, sparse, hnu, eu, dim.trans hc, h⟩
