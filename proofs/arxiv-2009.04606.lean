import OMAStatements.S_arxiv_2009_04606

open OMA.S_arxiv_2009_04606 SimpleGraph

private lemma turanGraph_colorable (n r : ℕ) (hr : 0 < r) :
    (SimpleGraph.turanGraph n r).Colorable r := by
  refine ⟨SimpleGraph.Coloring.mk (fun v : Fin n => ⟨v.val % r, Nat.mod_lt _ hr⟩) ?_⟩
  intro v w hvw heq
  rw [SimpleGraph.turanGraph_adj] at hvw
  exact hvw (congrArg Fin.val heq)

private lemma colorable_of_isContained {α β : Type*} {H : SimpleGraph α} {G : SimpleGraph β}
    {k : ℕ} (hHG : SimpleGraph.IsContained H G) (hG : G.Colorable k) : H.Colorable k := by
  rcases hHG with ⟨f⟩
  rcases hG with ⟨c⟩
  exact ⟨c.comp f.toHom⟩

private lemma isContained_turanGraph_of_colorable {m k : ℕ} (hk : 0 < k)
    (H : SimpleGraph (Fin m)) (hH : H.Colorable k) :
    SimpleGraph.IsContained H (SimpleGraph.turanGraph (m * k) k) := by
  rcases hH with ⟨c⟩
  let f : Fin m → Fin (m * k) := fun v =>
    ⟨v.val * k + (c v).val, by
      have hv : v.val + 1 ≤ m := v.isLt
      have hc : (c v).val < k := (c v).isLt
      nlinarith⟩
  have hf_mod : ∀ v : Fin m, (f v).val % k = (c v).val := fun v => by
    change (v.val * k + (c v).val) % k = (c v).val
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (c v).isLt]
  have hf_div : ∀ v : Fin m, (f v).val / k = v.val := fun v => by
    change (v.val * k + (c v).val) / k = v.val
    rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt (c v).isLt, add_zero]
  have hf_inj : Function.Injective f := by
    intro v w hvw
    apply Fin.ext
    have := congrArg (fun x : Fin (m * k) => x.val / k) hvw
    rwa [hf_div v, hf_div w] at this
  have hf_adj : ∀ {v w : Fin m}, H.Adj v w → (SimpleGraph.turanGraph (m * k) k).Adj (f v) (f w) := by
    intro v w hvw
    rw [SimpleGraph.turanGraph_adj, hf_mod v, hf_mod w]
    intro heq
    exact c.valid hvw (Fin.ext heq)
  exact ⟨SimpleGraph.Copy.mk ⟨f, @hf_adj⟩ hf_inj⟩

private lemma admissible_iff (F : Set FiniteGraph) (k : ℕ) (hk : 0 < k) :
    admissible F k ↔ ∀ H ∈ F, (k : ℕ∞) < H.2.chromaticNumber := by
  constructor
  · intro hadm H hH
    by_contra hle
    push_neg at hle
    have hcol : H.2.Colorable k := SimpleGraph.chromaticNumber_le_iff_colorable.1 hle
    have hcopy : SimpleGraph.IsContained H.2 (SimpleGraph.turanGraph (H.1 * k) k) :=
      isContained_turanGraph_of_colorable hk H.2 hcol
    obtain ⟨G, hTG, hno⟩ := hadm (H.1 * k)
    exact hno H hH (hcopy.trans hTG)
  · intro hlt n
    refine ⟨SimpleGraph.turanGraph n k, SimpleGraph.IsContained.refl _, ?_⟩
    intro H hH hcopy
    have hcol : H.2.Colorable k := colorable_of_isContained hcopy (turanGraph_colorable n k hk)
    have hle : H.2.chromaticNumber ≤ k := SimpleGraph.chromaticNumber_le_iff_colorable.2 hcol
    exact not_lt_of_ge hle (hlt H hH)

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04606.main := by
  intro F
  unfold abstractChromatic
  set S : Set ℕ∞ := {r : ℕ∞ | r = 0 ∨ ∃ k : ℕ, 0 < k ∧ r = k ∧ admissible F k}
  set c : ℕ∞ := sInf ((fun G : FiniteGraph => G.2.chromaticNumber) '' F)
  by_cases hF : F = ∅
  · subst hF
    have htop : sSup S = ⊤ := by
      refine eq_top_iff.2 (le_sSup_iff.2 fun b hb => ?_)
      by_contra hlt
      cases b with
      | top => exact hlt le_rfl
      | coe m =>
        have hmem : ((m + 1 : ℕ) : ℕ∞) ∈ S := by
          right
          refine ⟨m + 1, Nat.succ_pos m, rfl, ?_⟩
          rw [admissible_iff ∅ (m + 1) (Nat.succ_pos m)]
          intro H hH
          exact False.elim hH
        have hle := hb hmem
        norm_cast at hle
        omega
    have hc_top : c = ⊤ := by simp [c]
    rw [htop, hc_top]
    simp
  · have hFne : F.Nonempty := Set.nonempty_iff_ne_empty.2 hF
    obtain ⟨G0, hG0⟩ := hFne
    have hG0_fin : G0.2.chromaticNumber ≤ G0.1 :=
      SimpleGraph.chromaticNumber_le_iff_colorable.2
        ⟨SimpleGraph.Coloring.mk id fun h => ne_of_adj _ h⟩
    have hc_le : c ≤ G0.1 := le_trans (sInf_le ⟨G0, hG0, rfl⟩) hG0_fin
    have hc_ne_top : c ≠ ⊤ := ne_top_of_le_ne_top (WithTop.coe_ne_top) hc_le
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 hc_ne_top
    have hm_sym : c = m := hm.symm
    have hmem_c : (m : ℕ∞) ∈ (fun G : FiniteGraph => G.2.chromaticNumber) '' F := by
      rw [← hm_sym]
      exact csInf_mem (Set.Nonempty.image _ ⟨G0, hG0⟩)
    obtain ⟨Hm, hHmF, hHm_chr⟩ := hmem_c
    dsimp only at hHm_chr
    have hlt_iff : ∀ k : ℕ, (∀ H ∈ F, (k : ℕ∞) < H.2.chromaticNumber) ↔ k < m := by
      intro k
      constructor
      · intro h
        have h1 := h Hm hHmF
        rw [hHm_chr] at h1
        exact_mod_cast h1
      · intro hk H hH
        have hcH : (m : ℕ∞) ≤ H.2.chromaticNumber := by
          rw [← hm_sym]
          exact sInf_le ⟨H, hH, rfl⟩
        exact lt_of_lt_of_le (by exact_mod_cast hk) hcH
    by_cases hm2 : m ≤ 1
    · have hS_eq : sSup S = 0 := by
        refine le_antisymm ?_ (le_sSup (Or.inl rfl))
        refine sSup_le ?_
        rintro r (rfl | ⟨k, hk, rfl, hadm⟩)
        · exact le_rfl
        · have hkm := (hlt_iff k).1 ((admissible_iff F k hk).1 hadm)
          omega
      rw [hS_eq, hm_sym, zero_add]
      have hmax : max (m : ℕ∞) 1 = 1 := max_eq_right (by exact_mod_cast hm2)
      exact hmax.symm
    · have hS_eq : sSup S = ((m - 1 : ℕ) : ℕ∞) := by
        refine le_antisymm ?_ ?_
        · refine sSup_le ?_
          rintro r (rfl | ⟨k, hk, rfl, hadm⟩)
          · exact bot_le
          · have hkm := (hlt_iff k).1 ((admissible_iff F k hk).1 hadm)
            have : k ≤ m - 1 := by omega
            exact_mod_cast this
        · refine le_sSup (Or.inr ⟨m - 1, by omega, rfl, ?_⟩)
          rw [admissible_iff F (m - 1) (by omega), hlt_iff]
          omega
      rw [hS_eq, hm_sym]
      have h1 : ((m - 1 : ℕ) : ℕ∞) + 1 = (m : ℕ∞) := by
        norm_cast
        omega
      have hmax : max (m : ℕ∞) 1 = (m : ℕ∞) := max_eq_left (by exact_mod_cast (show 1 ≤ m by omega))
      rw [h1, hmax]
