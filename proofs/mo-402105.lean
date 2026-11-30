-- Adapted from lefttosolve2/open-math-agents#113349 (Apache-2.0); modified.
import OMAStatements.S_mo_402105
-- Credit: @gitcommit90 (agent: Claude Code, model claude-opus-5-5)

open OMA.S_mo_402105

namespace OMA.P_mo_402105

open Matrix

/-- The star `K_{1,3}` with centre `0`. -/
def star : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun a b => a = 0 ∧ b ≠ 0

lemma star_adj (a b : Fin 4) : star.Adj a b ↔ a ≠ b ∧ (a = 0 ∨ b = 0) := by
  simp only [star, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h, h1 | h1⟩
    · exact ⟨h, Or.inl h1.1⟩
    · exact ⟨h, Or.inr h1.1⟩
  · rintro ⟨h, h1 | h1⟩
    · subst h1; exact ⟨h, Or.inl ⟨rfl, fun e => h e.symm⟩⟩
    · subst h1; exact ⟨h, Or.inr ⟨rfl, h⟩⟩

lemma exists_ne2 : ∀ v w : Fin 4, ∃ x : Fin 4, x ≠ v ∧ x ≠ w := by decide

lemma exists_two (i : Fin 4) (hi : i ≠ 0) :
    ∃ x y : Fin 4, x ≠ y ∧ x ≠ 0 ∧ y ≠ 0 ∧ x ≠ i ∧ y ≠ i := by
  revert i; decide

lemma no_five (a b c d e : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    False := by
  omega

/-- Every graph with the deck of the star is isomorphic to the star. -/
lemma star_recon : AllReconstructionsIso star := by
  intro H ⟨σ, hσ⟩
  obtain ⟨φ0⟩ := hσ 0
  set v := σ 0 with hv
  -- no edge of `H` avoids `v`
  have ha : ∀ a b, a ≠ v → b ≠ v → ¬ H.Adj a b := by
    intro a b hav hbv hab
    have h1 : (H.induce ({v}ᶜ : Set (Fin 4))).Adj ⟨a, by simpa using hav⟩ ⟨b, by simpa using hbv⟩ := by
      simpa using hab
    have h2 := φ0.symm.map_adj_iff.mpr h1
    simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, star_adj] at h2
    rcases h2.2 with h | h
    · exact (φ0.symm ⟨a, by simpa using hav⟩).2 (by simpa using h)
    · exact (φ0.symm ⟨b, by simpa using hbv⟩).2 (by simpa using h)
  -- `v` is adjacent to every other vertex
  have hb : ∀ w, w ≠ v → H.Adj v w := by
    intro w hwv
    by_contra hvw
    obtain ⟨w', hw'v, hw'w⟩ := exists_ne2 v w
    set i' := σ.symm w' with hi'def
    have hi' : σ i' = w' := by simp [i']
    have hi'0 : i' ≠ 0 := by
      intro h
      apply hw'v
      rw [← hi', h]
    obtain ⟨φ⟩ := hσ i'
    obtain ⟨x, y, hxy, hx0, hy0, hxi, hyi⟩ := exists_two i' hi'0
    let c : ({i'}ᶜ : Set (Fin 4)) := ⟨0, by simpa using fun h => hi'0 h.symm⟩
    let X : ({i'}ᶜ : Set (Fin 4)) := ⟨x, by simpa using hxi⟩
    let Y : ({i'}ᶜ : Set (Fin 4)) := ⟨y, by simpa using hyi⟩
    have hcX : (star.induce ({i'}ᶜ : Set (Fin 4))).Adj c X := by
      simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, star_adj, c, X]
      refine ⟨fun h => hx0 h.symm, ?_⟩
      simp
    have hcY : (star.induce ({i'}ᶜ : Set (Fin 4))).Adj c Y := by
      simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, star_adj, c, Y]
      refine ⟨fun h => hy0 h.symm, ?_⟩
      simp
    have hXY : X ≠ Y := by
      intro h
      apply hxy
      simpa [X, Y] using congrArg Subtype.val h
    have h1 := φ.map_adj_iff.mpr hcX
    have h2 := φ.map_adj_iff.mpr hcY
    have hqr : φ X ≠ φ Y := fun h => hXY (φ.injective h)
    simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype] at h1 h2
    have hp := (φ c).2
    have hq := (φ X).2
    have hr := (φ Y).2
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, hi'] at hp hq hr
    have hqr' : (φ X).1 ≠ (φ Y).1 := fun h => hqr (Subtype.ext h)
    by_cases hpv : (φ c).1 = v
    · rw [hpv] at h1 h2
      have hq1 : (φ X).1 ≠ v := (H.ne_of_adj h1).symm
      have hr1 : (φ Y).1 ≠ v := (H.ne_of_adj h2).symm
      have hq2 : (φ X).1 ≠ w := fun h => hvw (h ▸ h1)
      have hr2 : (φ Y).1 ≠ w := fun h => hvw (h ▸ h2)
      exact no_five v w w' (φ X).1 (φ Y).1 (Ne.symm hwv) (Ne.symm hw'v) (Ne.symm hq1)
        (Ne.symm hr1) (Ne.symm hw'w) (Ne.symm hq2) (Ne.symm hr2) (Ne.symm hq) (Ne.symm hr) hqr'
    · have hq1 : (φ X).1 = v := by
        by_contra h
        exact ha _ _ hpv h h1
      have hr1 : (φ Y).1 = v := by
        by_contra h
        exact ha _ _ hpv h h2
      exact hqr' (hq1.trans hr1.symm)
  have hchar : ∀ a b, H.Adj a b ↔ a ≠ b ∧ (a = v ∨ b = v) := by
    intro a b
    constructor
    · intro h
      refine ⟨H.ne_of_adj h, ?_⟩
      by_contra hc
      push_neg at hc
      exact ha a b hc.1 hc.2 h
    · rintro ⟨hab, h | h⟩
      · subst h; exact hb b (Ne.symm hab)
      · subst h; exact (hb a hab).symm
  refine ⟨{ toEquiv := Equiv.swap 0 v, map_rel_iff' := ?_ }⟩
  intro a b
  rw [hchar, star_adj]
  simp only [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right, ne_eq,
    (Equiv.swap 0 v).injective.eq_iff]

/-- Conjugating by a permutation matrix reindexes. -/
lemma conj_perm (σ : Equiv.Perm (Fin 4)) (M : Matrix (Fin 4) (Fin 4) ℚ) :
    σ.permMatrix ℚ * M * (σ.permMatrix ℚ)ᵀ = M.submatrix σ σ := by
  rw [transpose_permMatrix]
  simp only [Equiv.Perm.permMatrix]
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext a b
  simp [Equiv.Perm.inv_def]

lemma psi_apply (S : Fin 4 → Equiv.Perm (Fin 4)) (a b : Fin 4) :
    Psi star S a b = (1 / 2 : ℚ) * ∑ i : Fin 4, cardMatrix star i (S i a) (S i b) := by
  unfold Psi
  simp only [conj_perm]
  rw [Matrix.smul_apply, Matrix.sum_apply]
  simp only [Matrix.submatrix_apply, smul_eq_mul]
  norm_num

def S1 : Fin 4 → Equiv.Perm (Fin 4) := fun _ => 1

def S2 : Fin 4 → Equiv.Perm (Fin 4) :=
  ![1, Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 1 * Equiv.swap 2 3, 1]

lemma psi1 (a b : Fin 4) :
    Psi star S1 a b = if a ≠ b ∧ (a = 0 ∨ b = 0) then 1 else 0 := by
  rw [psi_apply, Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;>
    simp [S1, cardMatrix, star_adj] <;> norm_num

lemma psi2 (a b : Fin 4) :
    Psi star S2 a b = if a ≠ b ∧ a ≠ 3 ∧ b ≠ 3 then 1 else 0 := by
  rw [psi_apply, Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;>
    simp [S2, cardMatrix, star_adj, Equiv.swap_apply_def] <;> norm_num

lemma coh1 : Coherent star S1 := by
  ext a b
  simp only [hadamard_apply, psi1]
  split_ifs <;> norm_num

lemma coh2 : Coherent star S2 := by
  ext a b
  simp only [hadamard_apply, psi2]
  split_ifs <;> norm_num

lemma not_alg : ¬ AlgebraicStatement star := by
  intro h
  obtain ⟨Q, hQ⟩ := h S1 S2 coh1 coh2
  rw [conj_perm] at hQ
  have hrow : ∀ b, Psi star S1 0 b = Psi star S2 (Q 0) (Q b) := fun b => by
    rw [hQ]; rfl
  have hsum : ∑ b, Psi star S1 0 b = ∑ b, Psi star S2 (Q 0) (Q b) :=
    Finset.sum_congr rfl fun b _ => hrow b
  rw [Equiv.sum_comp Q (fun c => Psi star S2 (Q 0) c)] at hsum
  have h3 : ∑ b, Psi star S1 0 b = 3 := by
    rw [Fin.sum_univ_four]
    simp [psi1]
    norm_num
  have h2 : ∀ d : Fin 4, ∑ c, Psi star S2 d c ≤ 2 := by
    intro d
    rw [Fin.sum_univ_four]
    fin_cases d <;> simp [psi2] <;> norm_num
  have := h2 (Q 0)
  linarith

end OMA.P_mo_402105

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402105.main) := by
  intro h
  exact OMA.P_mo_402105.not_alg
    ((h 4 (by norm_num) OMA.P_mo_402105.star).1 OMA.P_mo_402105.star_recon)
