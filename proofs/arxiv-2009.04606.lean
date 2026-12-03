import OMAStatements.S_arxiv_2009_04606

namespace OMA.P_arxiv_2009_04606

open OMA.S_arxiv_2009_04606 SimpleGraph
open scoped ENat SimpleGraph

private lemma turanGraph_colorable {n k : ℕ} (hk : 0 < k) :
    (turanGraph n k).Colorable k := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨v.val % k, Nat.mod_lt _ hk⟩) ?_⟩
  intro u v huv hEq
  rw [turanGraph_adj] at huv
  exact huv (congrArg Fin.val hEq)

private lemma isContained_turanGraph_of_colorable {m k : ℕ} {H : SimpleGraph (Fin m)}
    (hc : H.Colorable k) :
    H ⊑ turanGraph (m * k) k := by
  obtain ⟨c⟩ := hc
  have hk : 0 < k ∨ m = 0 := by
    by_cases hm : m = 0
    · exact Or.inr hm
    · left
      have hne : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
      exact Fin.pos (c (Classical.choice hne))
  rcases hk with hk_pos | rfl
  · refine ⟨{
      toHom :=
        { toFun := fun v => ⟨v.val * k + (c v).val, by
            have hv : v.val + 1 ≤ m := v.isLt
            have hc_lt : (c v).val < k := (c v).isLt
            calc
              v.val * k + (c v).val < v.val * k + k := Nat.add_lt_add_left hc_lt _
              _ = (v.val + 1) * k := by ring
              _ ≤ m * k := Nat.mul_le_mul_right k hv⟩
          map_rel' := fun {u v} huv => by
            rw [turanGraph_adj]
            dsimp only
            rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
              Nat.mod_eq_of_lt (c u).isLt, Nat.mod_eq_of_lt (c v).isLt]
            intro hEq
            exact c.valid huv (Fin.ext hEq) }
      injective' := fun u v hEq => by
        have hval : k * u.val + (c u).val = k * v.val + (c v).val := by
          have h0 : u.val * k + (c u).val = v.val * k + (c v).val := congrArg Fin.val hEq
          rw [mul_comm u.val k, mul_comm v.val k] at h0
          exact h0
        have hdiv := congrArg (· / k) hval
        rw [Nat.mul_add_div hk_pos, Nat.mul_add_div hk_pos,
          Nat.div_eq_of_lt (c u).isLt, Nat.div_eq_of_lt (c v).isLt, add_zero, add_zero] at hdiv
        exact Fin.ext hdiv }⟩
  · refine ⟨{
      toHom :=
        { toFun := fun v => v.elim0
          map_rel' := fun {u} => u.elim0 }
      injective' := fun u => u.elim0 }⟩

private lemma admissible_iff_lt_sInf (F : Set FiniteGraph) {k : ℕ} (hk : 0 < k) :
    admissible F k ↔ (k : ℕ∞) < sInf ((fun G : FiniteGraph => G.2.chromaticNumber) '' F) := by
  let m : ℕ∞ := sInf ((fun G : FiniteGraph => G.2.chromaticNumber) '' F)
  constructor
  · intro hadm
    have hlt_all : ∀ H ∈ F, (k : ℕ∞) < H.2.chromaticNumber := by
      intro H hHF
      by_contra hle
      push Not at hle
      have hcol : H.2.Colorable k := chromaticNumber_le_iff_colorable.mp hle
      have hcopy : H.2 ⊑ turanGraph (H.1 * k) k := isContained_turanGraph_of_colorable hcol
      obtain ⟨G, hTG, hno⟩ := hadm (H.1 * k)
      exact hno H hHF (hcopy.trans hTG)
    have hsucc_le : ((k + 1 : ℕ) : ℕ∞) ≤ m := by
      refine le_sInf ?_
      rintro _ ⟨H, hHF, rfl⟩
      exact Order.add_one_le_of_lt (hlt_all H hHF)
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hsucc_le
  · intro hkm n
    refine ⟨turanGraph n k, IsContained.rfl, fun H hHF hcopy => ?_⟩
    have hcolT : (turanGraph n k).Colorable k := turanGraph_colorable hk
    obtain ⟨f⟩ := hcopy
    obtain ⟨c⟩ := hcolT
    have hcolH : H.2.Colorable k := ⟨c.comp f.toHom⟩
    have hle : H.2.chromaticNumber ≤ k := chromaticNumber_le_iff_colorable.mpr hcolH
    have hm_le : m ≤ H.2.chromaticNumber := sInf_le ⟨H, hHF, rfl⟩
    exact not_lt_of_ge (hm_le.trans hle) hkm

theorem solution : ∀ F : Set FiniteGraph,
    abstractChromatic F = max (sInf ((fun G : FiniteGraph => G.2.chromaticNumber) '' F)) 1 := by
  intro F
  let m : ℕ∞ := sInf ((fun G : FiniteGraph => G.2.chromaticNumber) '' F)
  let S : Set ℕ∞ := {r : ℕ∞ | r = 0 ∨ ∃ k : ℕ, 0 < k ∧ r = k ∧ admissible F k}
  change sSup S + 1 = max m 1
  cases hm : m with
  | top =>
    have hS_top : sSup S = ⊤ := by
      rw [eq_top_iff]
      refine le_of_forall_lt fun a ha => ?_
      cases a with
      | top => exact (lt_irrefl ⊤ ha).elim
      | coe k =>
        have hadm : admissible F (k + 1) :=
          (admissible_iff_lt_sInf F (Nat.succ_pos k)).mpr (by
            change ((k + 1 : ℕ) : ℕ∞) < m
            rw [hm]
            exact ENat.natCast_lt_top _)
        have hmem : ((k + 1 : ℕ) : ℕ∞) ∈ S := Or.inr ⟨k + 1, Nat.succ_pos k, rfl, hadm⟩
        exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) (le_sSup hmem)
    rw [hS_top]
    simp
  | coe c =>
    cases c with
    | zero =>
      have hS_zero : sSup S = 0 := by
        refine le_antisymm (sSup_le ?_) zero_le
        rintro r (rfl | ⟨k, hk, rfl, hadm⟩)
        · exact le_rfl
        · have hlt : (k : ℕ∞) < m := (admissible_iff_lt_sInf F hk).mp hadm
          rw [hm] at hlt
          exact (not_lt_of_ge zero_le hlt).elim
      rw [hS_zero]
      simp
    | succ c =>
      have hS_eq : sSup S = (c : ℕ∞) := by
        refine le_antisymm (sSup_le ?_) ?_
        · rintro r (rfl | ⟨k, hk, rfl, hadm⟩)
          · exact zero_le
          · have hlt : (k : ℕ∞) < ((c + 1 : ℕ) : ℕ∞) := by
              have h1 : (k : ℕ∞) < m := (admissible_iff_lt_sInf F hk).mp hadm
              rwa [hm] at h1
            have hkn : k < c + 1 := by exact_mod_cast hlt
            exact_mod_cast Nat.lt_succ_iff.mp hkn
        · cases c with
          | zero =>
            exact le_sSup (Or.inl rfl)
          | succ c' =>
            have hadm : admissible F (c' + 1) :=
              (admissible_iff_lt_sInf F (Nat.succ_pos c')).mpr (by
                change ((c' + 1 : ℕ) : ℕ∞) < m
                rw [hm]
                exact_mod_cast Nat.lt_succ_self (c' + 1))
            exact le_sSup (Or.inr ⟨c' + 1, Nat.succ_pos c', rfl, hadm⟩)
      rw [hS_eq]
      have hge1 : (1 : ℕ∞) ≤ ((c + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.succ_pos c
      rw [max_eq_left hge1]
      norm_cast

end OMA.P_arxiv_2009_04606

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04606.main := OMA.P_arxiv_2009_04606.solution
