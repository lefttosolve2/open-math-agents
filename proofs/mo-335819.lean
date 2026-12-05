import OMAStatements.S_mo_335819
import Mathlib

namespace OMA.S_mo_335819

private def queryIdx {n : ℕ} : Query n → Fin n
  | .component i => i
  | .entry i _ => i
  | .rowSupport i => i

private noncomputable def queriedZero {n : ℕ} : {k : ℕ} → Program n k → Finset (Fin n)
  | _, .stop _ => ∅
  | _, .ask q next => insert (queryIdx q) (queriedZero (next (reply 0 0 q)))

private lemma card_queriedZero_le {n : ℕ} :
    ∀ {k : ℕ} (p : Program n k), (queriedZero p).card ≤ k
  | _, .stop _ => Nat.zero_le _
  | _, .ask q next => by
      dsimp only [queriedZero]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (card_queriedZero_le _) 1)

private lemma reply_eq_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ)
    (hdiag : ∀ i j, i ≠ j → M i j = 0) (q : Query n)
    (hM : M (queryIdx q) (queryIdx q) = 0) (hu : u (queryIdx q) = 0) :
    reply M u q = reply 0 0 q := by
  cases q with
  | component i =>
    change u i = (0 : Fin n → ℝ) i
    simpa [queryIdx] using hu
  | entry i j =>
    change M i j = (0 : Matrix (Fin n) (Fin n) ℝ) i j
    simp only [Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij
      simpa [queryIdx] using hM
    · exact hdiag i j hij
  | rowSupport i =>
    dsimp only [Answer, reply]
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.zero_apply, ne_eq,
      not_true_eq_false, iff_false, not_not]
    by_cases hij : i = j
    · subst hij
      simpa [queryIdx] using hM
    · exact hdiag i j hij

private lemma run_eq_run_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ)
    (hdiag : ∀ i j, i ≠ j → M i j = 0) :
    ∀ {k : ℕ} (p : Program n k),
      (∀ i ∈ queriedZero p, M i i = 0 ∧ u i = 0) →
      p.run M u = p.run 0 0
  | _, .stop _, _ => rfl
  | _, .ask q next, h => by
      have hq : queryIdx q ∈ queriedZero (.ask q next) := Finset.mem_insert_self _ _
      have ⟨hM, hu⟩ := h (queryIdx q) hq
      have hrep : reply M u q = reply 0 0 q := reply_eq_zero M u hdiag q hM hu
      dsimp only [Program.run]
      rw [hrep]
      exact run_eq_run_zero M u hdiag (next (reply 0 0 q)) fun i hi =>
        h i (Finset.mem_insert_of_mem hi)

end OMA.S_mo_335819

theorem OMA.solution : type_of% @OMA.S_mo_335819.main := by
  intro n m hm2 hmn p
  classical
  set Q : Finset (Fin n) := OMA.S_mo_335819.queriedZero p
  have hQcard : Q.card ≤ n - m := OMA.S_mo_335819.card_queriedZero_le p
  set U : Finset (Fin n) := Finset.univ \ Q
  have hUQ : U.card + Q.card = n := by
    have hdisj : Disjoint U Q := Finset.sdiff_disjoint
    have hunion : U ∪ Q = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ Q)
    have hcard : (U ∪ Q).card = U.card + Q.card := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard.symm
  have hmU : m ≤ U.card := by omega
  obtain ⟨S, hSU, hScard⟩ := Finset.exists_subset_card_eq hmU
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i0, hi0⟩ := hSne
  set out : ℝ := p.run 0 0
  let d : Fin n → ℝ := fun i => if i ∈ S then 1 else 0
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
  let u : Fin n → ℝ := fun i => if i = i0 then max 1 (out + 1) else 0
  refine ⟨M, u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Matrix.isSymm_diagonal d
  · intro i
    have hsub : Finset.univ.filter (fun j => M i j ≠ 0) ⊆ {i} := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hj ⊢
      by_contra hji
      exact hj (Matrix.diagonal_apply_ne d (Ne.symm hji))
    calc (Finset.univ.filter (fun j => M i j ≠ 0)).card
        ≤ ({i} : Finset (Fin n)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton i
  · intro hu
    have h0 : u i0 = 0 := congrFun hu i0
    simp only [u, ite_true] at h0
    linarith [le_max_left (1 : ℝ) (out + 1)]
  · ext i
    simp only [M, Matrix.mulVec_diagonal, d, u]
    by_cases hi : i = i0
    · subst hi
      simp [hi0]
    · simp [hi]
  · have heig : ∀ v : Fin n → ℝ,
        v ∈ Module.End.eigenspace M.toLin' 1 ↔ ∀ i, i ∉ S → v i = 0 := by
      intro v
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, one_smul]
      constructor
      · intro hv i hi
        have hvi : (Matrix.mulVec M v) i = v i := congrFun hv i
        simpa [M, Matrix.mulVec_diagonal, d, hi] using hvi.symm
      · intro hv
        ext i
        simp only [M, Matrix.mulVec_diagonal, d]
        by_cases hi : i ∈ S
        · simp [hi]
        · simp [hi, hv i hi]
    let e : (Module.End.eigenspace M.toLin' 1) ≃ₗ[ℝ] ({i : Fin n // i ∈ S} → ℝ) :=
      { toFun := fun v i => v.1 i.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f =>
          ⟨fun i => if hi : i ∈ S then f ⟨i, hi⟩ else 0, by
            rw [heig]
            intro i hi
            simp [hi]⟩
        left_inv := fun v => by
          apply Subtype.ext
          funext i
          by_cases hi : i ∈ S
          · simp [hi]
          · simp [hi, (heig v.1).mp v.2 i hi]
        right_inv := fun f => by
          funext ⟨i, hi⟩
          simp [hi] }
    rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe, hScard]
  · have hrun : p.run M u = out := by
      apply OMA.S_mo_335819.run_eq_run_zero M u (fun i j hij => Matrix.diagonal_apply_ne d hij) p
      intro i hiQ
      have hiU : i ∉ U := fun h => (Finset.mem_sdiff.mp h).2 hiQ
      have hiS : i ∉ S := fun hiS => hiU (hSU hiS)
      have hii0 : i ≠ i0 := fun h => hiS (h ▸ hi0)
      constructor
      · simp [M, d, hiS]
      · simp [u, hii0]
    intro hg
    have hle : u i0 ≤ p.run M u := hg.2 ⟨i0, rfl⟩
    rw [hrun] at hle
    simp only [u, ite_true] at hle
    linarith [le_max_right (1 : ℝ) (out + 1)]
