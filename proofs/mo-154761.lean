import OMAStatements.S_mo_154761
import Mathlib

open Matrix Polynomial

namespace OMA

def gm : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0,1;1,1]

def gg : GL (Fin 2) (ZMod 2) := ⟨gm, gm * gm, by decide, by decide⟩

lemma gg_pow3 : gg ^ 3 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma gg_ne : gg ≠ 1 := by
  intro h
  have := congrArg (fun x : GL (Fin 2) (ZMod 2) => (x : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0) h
  simp [gg, gm] at this

lemma card_G : Nat.card (Subgroup.zpowers gg) = 3 := by
  rw [Nat.card_zpowers]
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact orderOf_eq_prime gg_pow3 gg_ne

lemma four : ∀ v x : Fin 2 → ZMod 2, v ≠ 0 → x = 0 ∨ x = v ∨ x = gm *ᵥ v ∨ x = v + gm *ᵥ v := by
  decide

lemma irr (W : Submodule (ZMod 2) (Fin 2 → ZMod 2))
    (hW : ∀ g ∈ Subgroup.zpowers gg, ∀ v ∈ W, (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hgv : gm *ᵥ v ∈ W := hW gg (Subgroup.mem_zpowers gg) v hv
  rw [eq_top_iff]
  intro x _
  rcases four v x hv0 with rfl | rfl | rfl | rfl
  · exact W.zero_mem
  · exact hv
  · exact hgv
  · exact W.add_mem hv hgv

abbrev KK := AlgebraicClosure (ZMod 2)

lemma exists_om : ∃ ω : KK, ω ^ 2 + ω + 1 = 0 := by
  have hp : (X ^ 2 + X + 1 : (KK)[X]).degree ≠ 0 := by
    rw [show (X ^ 2 + X + 1 : (KK)[X]).degree = 2 by compute_degree!]
    decide
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hp
  exact ⟨x, by simpa using hx⟩

lemma map_gm : gm.map (algebraMap (ZMod 2) KK) = !![0,1;1,1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gm]

lemma inv_pow (M : Matrix (Fin 2) (Fin 2) KK) (W : Submodule KK (Fin 2 → KK))
    (h : ∀ v ∈ W, M *ᵥ v ∈ W) (n : ℕ) : ∀ v ∈ W, (M ^ n) *ᵥ v ∈ W := by
  induction n with
  | zero => intro v hv; simpa using hv
  | succ n ih =>
    intro v hv
    rw [pow_succ, ← mulVec_mulVec]
    exact ih _ (h v hv)

lemma notabs : ∃ W : Submodule KK (Fin 2 → KK),
    (∀ g ∈ Subgroup.zpowers gg, ∀ v ∈ W,
      ((g : Matrix (Fin 2) (Fin 2) (ZMod 2)).map (algebraMap (ZMod 2) KK)) *ᵥ v ∈ W) ∧
    W ≠ ⊥ ∧ W ≠ ⊤ := by
  obtain ⟨ω, hω⟩ := exists_om
  have hω0 : ω ≠ 0 := by
    rintro rfl; simp at hω
  refine ⟨Submodule.span KK {![1, ω]}, ?_, ?_, ?_⟩
  · have hfin : IsOfFinOrder gg := isOfFinOrder_of_finite gg
    intro g hg
    rw [← hfin.mem_powers_iff_mem_zpowers] at hg
    obtain ⟨n, rfl⟩ := hg
    rw [Units.val_pow_eq_pow_val, ← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]
    apply inv_pow
    intro v hv
    rw [Submodule.mem_span_singleton] at hv ⊢
    obtain ⟨c, rfl⟩ := hv
    refine ⟨c * ω, ?_⟩
    change _ = (gm.map (algebraMap (ZMod 2) KK)) *ᵥ _
    rw [map_gm]
    ext i; fin_cases i
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
      have h2 : (2:KK) = 0 := by
        rw [← map_ofNat (algebraMap (ZMod 2) KK) 2]
        rw [show (2 : ZMod 2) = 0 by decide, map_zero]
      linear_combination (-c) * hω + (c * ω ^ 2) * h2
  · intro h
    have : (![1, ω] : Fin 2 → KK) ∈ (⊥ : Submodule KK (Fin 2 → KK)) :=
      h ▸ Submodule.mem_span_singleton_self _
    rw [Submodule.mem_bot] at this
    have := congrFun this 0
    simp at this
  · intro h
    have : (![1, 0] : Fin 2 → KK) ∈ Submodule.span KK {![1, ω]} := h ▸ Submodule.mem_top
    rw [Submodule.mem_span_singleton] at this
    obtain ⟨c, hc⟩ := this
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp at h0 h1
    subst h0
    simp at h1
    exact hω0 h1

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154761.main) := by
  intro hmain
  have hcop : ¬ ringChar (ZMod 2) ∣ Nat.card (Subgroup.zpowers OMA.gg) := by
    rw [ZMod.ringChar_zmod_n, OMA.card_G]; decide
  have hirr : OMA.S_mo_154761.IsIrreducible (Subgroup.zpowers OMA.gg) :=
    ⟨by decide, OMA.irr⟩
  obtain ⟨_, habs⟩ := hmain (ZMod 2) 2 (Subgroup.zpowers OMA.gg) hcop hirr
  obtain ⟨W, hW, hb, ht⟩ := OMA.notabs
  rcases habs OMA.KK W hW with h | h
  · exact hb h
  · exact ht h
