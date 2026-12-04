import OMAStatements.S_mo_453931

namespace OMA.X_mo_453931
open Polynomial

noncomputable def pts (n : ℕ) (j : Fin n) : ℂ := ((j : ℂ) + 1) * Complex.I

noncomputable def E (n : ℕ) (s : Fin n → ℝ) : Fin n → ℂ :=
  fun j => ∏ i, (pts n j - (s i : ℂ))

lemma E_eq (n : ℕ) (s : Fin n → ℝ) (j : Fin n) :
    E n s j = (∏ i, (X - C (s i : ℂ))).eval (pts n j) := by
  simp [E, eval_prod]

lemma continuous_E (n : ℕ) : Continuous (E n) := by
  apply continuous_pi; intro j
  apply continuous_finsetProd; intro i _
  exact continuous_const.sub (Complex.continuous_ofReal.comp (continuous_apply i))

lemma one_le_norm (x : ℝ) : 1 ≤ ‖Complex.I - (x : ℂ)‖ := by
  have := Complex.abs_im_le_norm (Complex.I - (x : ℂ))
  simpa using this

lemma abs_le_norm' (x : ℝ) : |x| ≤ ‖Complex.I - (x : ℂ)‖ := by
  have := Complex.abs_re_le_norm (Complex.I - (x : ℂ))
  simpa using this

lemma abs_le_E (n : ℕ) (s : Fin n → ℝ) (i : Fin n) :
    |s i| ≤ ‖E n s ⟨0, Fin.pos i⟩‖ := by
  have hp : pts n ⟨0, Fin.pos i⟩ = Complex.I := by simp [pts]
  simp only [E, norm_prod, hp]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have h1 := abs_le_norm' (s i)
  have h2 : (1 : ℝ) ≤ ∏ k ∈ Finset.univ.erase i, ‖Complex.I - (s k : ℂ)‖ := by
    calc (1 : ℝ) = ∏ k ∈ Finset.univ.erase i, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) (fun k _ => one_le_norm (s k))
  nlinarith [abs_nonneg (s i)]

lemma monic_P {n : ℕ} (u : Fin n → ℝ) : (∏ i, (X - C (u i : ℂ))).Monic :=
  monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)

lemma natDegree_P {n : ℕ} (u : Fin n → ℝ) : (∏ i, (X - C (u i : ℂ))).natDegree = n := by
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp

lemma P_eq_of_E_eq {n : ℕ} {s s' : Fin n → ℝ} (h : E n s = E n s') :
    (∏ i, (X - C (s i : ℂ))) = ∏ i, (X - C (s' i : ℂ)) := by
  apply Polynomial.eq_of_degree_sub_lt_of_eval_index_eq (s := Finset.univ) (v := pts n)
  · intro j _ k _ hjk
    simp only [pts] at hjk
    have h2 : ((j : ℂ) + 1) = ((k : ℂ) + 1) := mul_right_cancel₀ Complex.I_ne_zero hjk
    have h3 : ((j : ℕ) : ℂ) = ((k : ℕ) : ℂ) := by simpa using h2
    exact Fin.ext (by exact_mod_cast h3)
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    · have hdeg : ∀ u : Fin n → ℝ, (∏ i, (X - C (u i : ℂ))).degree = (n : WithBot ℕ) := by
        intro u
        rw [degree_eq_natDegree (monic_P u).ne_zero, natDegree_P]
      have hlt : ((∏ i, (X - C (s i : ℂ))) - ∏ i, (X - C (s' i : ℂ))).degree <
          (∏ i, (X - C (s i : ℂ))).degree := by
        apply degree_sub_lt_left
        · rw [hdeg, hdeg]
        · exact (monic_P s).ne_zero
        · rw [(monic_P s).leadingCoeff, (monic_P s').leadingCoeff]
      rw [hdeg] at hlt
      simpa using hlt
  · intro j _
    rw [← E_eq, ← E_eq, h]

lemma roots_P {n : ℕ} (u : Fin n → ℝ) :
    (∏ i, (X - C (u i : ℂ))).roots = ((List.ofFn u).map (fun x : ℝ => (x : ℂ)) : Multiset ℂ) := by
  rw [roots_prod _ _ (monic_P u).ne_zero]
  simp only [roots_X_sub_C]
  rw [← List.ofFn_comp', ← Fin.univ_val_map]
  simp [Multiset.bind_singleton]

lemma eq_of_P_eq {n : ℕ} {s s' : Fin n → ℝ} (hs : Antitone s) (hs' : Antitone s')
    (h : (∏ i, (X - C (s i : ℂ))) = ∏ i, (X - C (s' i : ℂ))) : s = s' := by
  have h1 := congrArg Polynomial.roots h
  rw [roots_P, roots_P] at h1
  have h2 : (List.ofFn s : Multiset ℝ) = (List.ofFn s' : Multiset ℝ) := by
    have := congrArg (Multiset.map Complex.re) h1
    simpa [Multiset.map_map, Function.comp_def] using this
  rw [Multiset.coe_eq_coe] at h2
  exact List.ofFn_injective (List.Perm.eq_of_sortedGE hs.sortedGE_ofFn hs'.sortedGE_ofFn h2)


lemma exists_sorted {n : ℕ} (r : Fin n → ℝ) : ∃ s : Fin n → ℝ, Antitone s ∧
    (∏ i, (X - C (r i : ℂ))) = ∏ i, (X - C (s i : ℂ)) := by
  refine ⟨r ∘ Tuple.sort r ∘ Fin.revPerm, ?_, ?_⟩
  · intro a b hab
    exact Tuple.monotone_sort r (Fin.rev_le_rev.2 hab)
  · exact (Equiv.prod_comp ((Fin.revPerm).trans (Tuple.sort r)) (fun i => X - C (r i : ℂ))).symm

lemma isClosed_antitone (n : ℕ) : IsClosed {s : Fin n → ℝ | Antitone s} := by
  have : {s : Fin n → ℝ | Antitone s} = ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {s | s j ≤ s i} := by
    ext s; simp [Antitone]
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le (continuous_apply j) (continuous_apply i)

lemma key (T : Type) [TopologicalSpace T] (n : ℕ) (p : T → ℂ[X])
    (hc : ∀ w : ℂ, Continuous (fun t => (p t).eval w))
    (hr : ∀ t, ∃ r : Fin n → ℝ, p t = ∏ i, (X - C (r i : ℂ))) :
    ∃ r : T → Fin n → ℝ, Continuous r ∧ (∀ t, Antitone (r t)) ∧
      ∀ t, p t = ∏ i, (X - C (r t i : ℂ)) := by
  have hs : ∀ t, ∃ s : Fin n → ℝ, Antitone s ∧ p t = ∏ i, (X - C (s i : ℂ)) := by
    intro t
    obtain ⟨r, hr⟩ := hr t
    obtain ⟨s, hs1, hs2⟩ := exists_sorted r
    exact ⟨s, hs1, hr.trans hs2⟩
  choose r hr1 hr2 using hs
  refine ⟨r, ?_, hr1, hr2⟩
  let V := ↥{s : Fin n → ℝ | Antitone s}
  let EV : V → (Fin n → ℂ) := fun s => E n s.1
  have hEVc : Continuous EV := (continuous_E n).comp continuous_subtype_val
  have hEVi : Function.Injective EV := by
    intro a b hab
    exact Subtype.ext (eq_of_P_eq a.2 b.2 (P_eq_of_E_eq hab))
  have hEVp : IsProperMap EV := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hEVc, fun K hK => ?_⟩
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
    apply Metric.isCompact_of_isClosed_isBounded
    · have : Subtype.val '' (EV ⁻¹' K) = {s | Antitone s} ∩ E n ⁻¹' K := by
        ext s
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨a.2, ha⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨s, h1⟩, h2, rfl⟩
      rw [this]
      exact (isClosed_antitone n).inter (hK.isClosed.preimage (continuous_E n))
    · rw [isBounded_iff_forall_norm_le]
      refine ⟨max B 0, ?_⟩
      rintro _ ⟨a, ha, rfl⟩
      refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i => ?_
      rw [Real.norm_eq_abs]
      calc |a.1 i| ≤ ‖E n a.1 ⟨0, Fin.pos i⟩‖ := abs_le_E n a.1 i
        _ ≤ ‖E n a.1‖ := norm_le_pi_norm _ _
        _ ≤ B := hB _ ha
        _ ≤ max B 0 := le_max_left _ _
  have hemb : Topology.IsEmbedding EV :=
    (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hEVc hEVi
      hEVp.isClosedMap).isEmbedding
  let rV : T → V := fun t => ⟨r t, hr1 t⟩
  have hrV : Continuous rV := by
    rw [hemb.continuous_iff]
    apply continuous_pi
    intro j
    have : (fun t => (EV ∘ rV) t j) = fun t => (p t).eval (pts n j) := by
      funext t
      simp only [Function.comp, EV, rV]
      rw [E_eq, ← hr2 t]
    rw [this]
    exact hc _
  exact continuous_subtype_val.comp hrV

end OMA.X_mo_453931

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_453931.main := by
  intro T _ n
  refine ⟨fun p hc hr => OMA.X_mo_453931.key T n p hc hr, fun a ha hh => ?_⟩
  have hc : ∀ w : ℂ, Continuous (fun t => ((a t).charpoly).eval w) := by
    intro w
    simp only [Matrix.eval_charpoly]
    exact (continuous_const.sub ha).matrix_det
  have hr : ∀ t, ∃ r : Fin n → ℝ, (a t).charpoly = ∏ i, (X - C (r i : ℂ)) := by
    intro t
    exact ⟨(hh t).eigenvalues, by rw [(hh t).charpoly_eq]; rfl⟩
  exact OMA.X_mo_453931.key T n (fun t => (a t).charpoly) hc hr
