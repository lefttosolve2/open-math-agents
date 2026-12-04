import OMAStatements.S_arxiv_2006_08012

/-!
# Vertices of the multimarginal transportation polytope are sparse

Proof of `OMA.S_arxiv_2006_08012.main` (arXiv:2006.08012, Lemma 2.2, Altschuler and Boix-Adsera):
an extreme point `P` of the transportation polytope `M(μ 0, ..., μ (k-1))` has at most
`n * k - k + 1` non-zero entries.

Method (the standard dimension count). Let `S` be the support of `P` and suppose
`|S| > k * (n - 1) + 1` (the case `n = 0` is trivial, the index set has at most one element).
Fix an index `l0 : Fin n`. The linear map sending a tensor to its total sum and to its marginals
at all `(i, l)` with `l ≠ l0` takes values in a space of dimension `k * (n - 1) + 1`, so its
restriction to the tensors supported on `S` has a non-zero kernel element `D`. The marginals of
`D` at `l0` vanish as well, because the marginals of `D` in a fixed direction `i` add up to the
total sum. For a small `ε > 0` both `P + ε • D` and `P - ε • D` are entrywise nonnegative (`D`
vanishes off the support of `P`), so both lie in the polytope, and `P` is their midpoint. This
contradicts extremality.
-/

namespace OMA.TransportVertex

open OMA.S_arxiv_2006_08012

theorem mem_transportPolytope {n k : ℕ} (μ : Fin k → Fin n → ℝ) (Q : (Fin k → Fin n) → ℝ) :
    Q ∈ transportPolytope μ ↔ (∀ j, 0 ≤ Q j) ∧ ∀ i l, marginal Q i l = μ i l :=
  Iff.rfl

theorem marginal_add {n k : ℕ} (A B : (Fin k → Fin n) → ℝ) (i : Fin k) (l : Fin n) :
    marginal (A + B) i l = marginal A i l + marginal B i l := by
  simp [marginal, Finset.sum_add_distrib]

theorem marginal_smul {n k : ℕ} (c : ℝ) (A : (Fin k → Fin n) → ℝ) (i : Fin k) (l : Fin n) :
    marginal (c • A) i l = c * marginal A i l := by
  simp [marginal, Finset.mul_sum]

/-- The marginals in a fixed direction `i` add up to the total sum. -/
theorem sum_marginal {n k : ℕ} (A : (Fin k → Fin n) → ℝ) (i : Fin k) :
    ∑ l, marginal A i l = ∑ j, A j := by
  unfold marginal
  exact Finset.sum_fiberwise Finset.univ (fun j : Fin k → Fin n => j i) A

/-- The linear map sending a tensor to its total sum (at `none`) and to its marginals at all
`(i, l)` with `l ≠ l0`. -/
noncomputable def constr (n k : ℕ) (l0 : Fin n) :
    ((Fin k → Fin n) → ℝ) →ₗ[ℝ] (Option (Fin k × {l : Fin n // l ≠ l0}) → ℝ) where
  toFun D o := Option.elim o (∑ j, D j) (fun p => marginal D p.1 p.2.1)
  map_add' A B := by
    funext o
    cases o with
    | none => simp [Finset.sum_add_distrib]
    | some p => simp [marginal_add]
  map_smul' c A := by
    funext o
    cases o with
    | none => simp [Finset.mul_sum]
    | some p => simp [marginal_smul]

theorem constr_none (n k : ℕ) (l0 : Fin n) (D : (Fin k → Fin n) → ℝ) :
    constr n k l0 D none = ∑ j, D j :=
  rfl

theorem constr_some (n k : ℕ) (l0 : Fin n) (D : (Fin k → Fin n) → ℝ) (i : Fin k)
    (l : {l : Fin n // l ≠ l0}) :
    constr n k l0 D (some (i, l)) = marginal D i l.1 :=
  rfl

/-- A linear map into a space of dimension less than `|S|` kills a non-zero vector supported
on `S`. -/
theorem exists_ne_zero_of_card_lt {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (S : Finset ι) (C : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (h : Fintype.card κ < S.card) :
    ∃ D : ι → ℝ, D ≠ 0 ∧ (∀ j, j ∉ S → D j = 0) ∧ C D = 0 := by
  classical
  -- extension by zero from `S` to all indices
  let E : (S → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun d j => if hj : j ∈ S then d ⟨j, hj⟩ else 0
      map_add' := by
        intro a b
        funext j
        by_cases hj : j ∈ S <;> simp [hj]
      map_smul' := by
        intro c a
        funext j
        by_cases hj : j ∈ S <;> simp [hj] }
  have hE : ∀ (d : S → ℝ) (s : S), E d s.1 = d s := by
    intro d s
    show (if hj : s.1 ∈ S then d ⟨s.1, hj⟩ else 0) = d s
    rw [dif_pos s.2]
  have hE' : ∀ (d : S → ℝ) (j : ι), j ∉ S → E d j = 0 := by
    intro d j hj
    show (if hj : j ∈ S then d ⟨j, hj⟩ else 0) = 0
    rw [dif_neg hj]
  by_contra hcon
  have hinj : Function.Injective (C.comp E) := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    by_contra hd0
    refine hcon ⟨E d, ?_, fun j hj => hE' d j hj, hd⟩
    intro h0
    apply hd0
    funext s
    have hs := congrFun h0 s.1
    rw [hE] at hs
    simpa using hs
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe] at hle
  omega

theorem card_support_le (n k : ℕ) (μ : Fin k → Fin n → ℝ) (P : (Fin k → Fin n) → ℝ)
    (hP : P ∈ (transportPolytope μ).extremePoints ℝ) :
    (Finset.univ.filter (fun j : Fin k → Fin n => P j ≠ 0)).card ≤ n * k - k + 1 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- `n = 0`: there is at most one index tuple
    subst hn
    have h1 : (Finset.univ.filter (fun j : Fin k → Fin 0 => P j ≠ 0)).card
        ≤ Fintype.card (Fin k → Fin 0) := Finset.card_le_univ _
    have h2 : Fintype.card (Fin k → Fin 0) ≤ 1 := by
      rw [Fintype.card_le_one_iff_subsingleton]
      exact ⟨fun f g => funext fun i => (f i).elim0⟩
    omega
  · by_contra hcon
    rw [not_le] at hcon
    obtain ⟨l0⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    -- the dimension count
    have hκ : Fintype.card (Option (Fin k × {l : Fin n // l ≠ l0})) = k * (n - 1) + 1 := by
      have h1 : Fintype.card {l : Fin n // l ≠ l0} = n - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
      rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, h1]
    have hlt : Fintype.card (Option (Fin k × {l : Fin n // l ≠ l0})) <
        (Finset.univ.filter (fun j : Fin k → Fin n => P j ≠ 0)).card := by
      rw [hκ]
      have h3 : k * (n - 1) = n * k - k := by
        rw [Nat.mul_sub_one, Nat.mul_comm k n]
      omega
    obtain ⟨D, hD0, hDS, hCD⟩ :=
      exists_ne_zero_of_card_lt (Finset.univ.filter (fun j : Fin k → Fin n => P j ≠ 0))
        (constr n k l0) hlt
    -- all marginals of `D` vanish
    have htot : ∑ j, D j = 0 := by
      have h := congrFun hCD none
      rw [constr_none] at h
      simpa using h
    have hne : ∀ (i : Fin k) (l : Fin n), l ≠ l0 → marginal D i l = 0 := by
      intro i l hl
      have h := congrFun hCD (some (i, ⟨l, hl⟩))
      rw [constr_some] at h
      simpa using h
    have hmarg : ∀ (i : Fin k) (l : Fin n), marginal D i l = 0 := by
      intro i l
      by_cases hl : l = l0
      · have hsum := sum_marginal D i
        have hsingle : ∑ l, marginal D i l = marginal D i l0 :=
          Finset.sum_eq_single l0 (fun b _ hb => hne i b hb)
            (fun h => absurd (Finset.mem_univ l0) h)
        rw [hsingle, htot] at hsum
        rw [hl]
        exact hsum
      · exact hne i l hl
    rw [mem_extremePoints] at hP
    obtain ⟨hPmem, hext⟩ := hP
    obtain ⟨hnonneg, hmargP⟩ := (mem_transportPolytope μ P).mp hPmem
    -- a step `ε > 0` small enough to stay nonnegative
    obtain ⟨ε, hε, hbound⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ j, ε * |D j| ≤ P j := by
      have hSne : (Finset.univ.filter (fun j : Fin k → Fin n => P j ≠ 0)).Nonempty := by
        rw [← Finset.card_pos]
        omega
      obtain ⟨j0, hj0, hmin⟩ :=
        Finset.exists_min_image _ (fun j : Fin k → Fin n => P j / (|D j| + 1)) hSne
      have hPpos : ∀ j, j ∈ Finset.univ.filter (fun j : Fin k → Fin n => P j ≠ 0) → 0 < P j := by
        intro j hj
        exact lt_of_le_of_ne (hnonneg j) (Ne.symm (Finset.mem_filter.mp hj).2)
      have hpos : 0 < P j0 / (|D j0| + 1) := div_pos (hPpos j0 hj0) (by positivity)
      refine ⟨P j0 / (|D j0| + 1), hpos, fun j => ?_⟩
      by_cases hj : j ∈ Finset.univ.filter (fun j : Fin k → Fin n => P j ≠ 0)
      · have h1 : P j0 / (|D j0| + 1) ≤ P j / (|D j| + 1) := hmin j hj
        have h2 : 0 < |D j| + 1 := by positivity
        have h3 : P j0 / (|D j0| + 1) * (|D j| + 1) ≤ P j := (le_div_iff₀ h2).mp h1
        nlinarith [abs_nonneg (D j)]
      · rw [hDS j hj]
        simpa using hnonneg j
    have hmem : ∀ c : ℝ, |c| ≤ ε → P + c • D ∈ transportPolytope μ := by
      intro c hc
      rw [mem_transportPolytope]
      refine ⟨fun j => ?_, fun i l => ?_⟩
      · have h1 : |c * D j| ≤ P j := by
          rw [abs_mul]
          exact le_trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) (hbound j)
        have h2 := neg_abs_le (c * D j)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      · rw [marginal_add, marginal_smul, hmarg, hmargP]
        simp
    have h1 : P + ε • D ∈ transportPolytope μ := hmem ε (abs_of_pos hε).le
    have h2 : P + (-ε) • D ∈ transportPolytope μ := hmem (-ε) (le_of_eq (by rw [abs_neg, abs_of_pos hε]))
    have hseg : P ∈ openSegment ℝ (P + ε • D) (P + (-ε) • D) := by
      show ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧
        a • (P + ε • D) + b • (P + (-ε) • D) = P
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have heq : P + ε • D = P := (hext _ h1 _ h2 hseg).1
    have hzero : ε • D = 0 := by simpa using heq
    rcases smul_eq_zero.mp hzero with h | h
    · exact hε.ne' h
    · exact hD0 h

end OMA.TransportVertex

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_08012.main :=
  OMA.TransportVertex.card_support_le
