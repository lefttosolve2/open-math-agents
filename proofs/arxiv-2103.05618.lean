import OMAStatements.S_arxiv_2103_05618

namespace OMA.P_arxiv_2103_05618

open OMA.S_arxiv_2103_05618 MvPolynomial

private lemma card_deg_le (n d : ℕ) :
    ((Finset.univ : Finset (Fin n → Fin (d + 1))).filter
      fun α => (∑ j : Fin n, (α j).val) ≤ d).card = (n + d).choose d := by
  induction n generalizing d with
  | zero =>
    simp
  | succ n ih =>
    induction d with
    | zero =>
      have heq : ((Finset.univ : Finset (Fin (n + 1) → Fin 1)).filter
          fun α => (∑ j : Fin (n + 1), (α j).val) ≤ 0) = Finset.univ := by
        ext α
        simp [Fin.eq_zero]
      rw [heq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      simp
    | succ d ihd =>
      -- Split by whether α 0 = 0 or α 0 ≥ 1
      let S := (Finset.univ : Finset (Fin (n + 1) → Fin (d + 2))).filter
        fun α => (∑ j : Fin (n + 1), (α j).val) ≤ d + 1
      let S0 := S.filter fun α => α 0 = 0
      let S1 := S.filter fun α => α 0 ≠ 0
      have hcard_split : S.card = S0.card + S1.card := by
        rw [← Finset.card_filter_add_card_filter_not (fun α => α 0 = 0)]
      have hS0 : S0.card = (n + (d + 1)).choose (d + 1) := by
        rw [← ih (d + 1)]
        refine Finset.card_bij (fun α _ => fun j : Fin n => α j.succ) ?_ ?_ ?_
        · intro α hα
          have ⟨hαS, hα0⟩ := Finset.mem_filter.mp hα
          have hsum := (Finset.mem_filter.mp hαS).2
          rw [Fin.sum_univ_succ, hα0, Fin.val_zero, zero_add] at hsum
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum⟩
        · intro α₁ hα₁ α₂ hα₂ heq
          have h10 := (Finset.mem_filter.mp hα₁).2
          have h20 := (Finset.mem_filter.mp hα₂).2
          funext j
          refine Fin.cases (by rw [h10, h20]) (fun k => congrFun heq k) j
        · intro β hβ
          have hsum := (Finset.mem_filter.mp hβ).2
          let α : Fin (n + 1) → Fin (d + 2) := Fin.cons 0 β
          refine ⟨α, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            simpa [α, Fin.sum_univ_succ] using hsum
          · funext j; simp [α]
      have hS1 : S1.card = (n + 1 + d).choose d := by
        rw [← ihd]
        refine Finset.card_bij
          (fun α hα => fun j : Fin (n + 1) =>
            if hj0 : j = 0 then ⟨(α 0).val - 1, by
              have hsum := (Finset.mem_filter.mp (Finset.mem_filter.mp hα).1).2
              have hle : (α 0).val ≤ ∑ k : Fin (n + 1), (α k).val :=
                Finset.single_le_sum (f := fun k : Fin (n + 1) => (α k).val)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (n + 1)))
              have hne : (α 0).val ≠ 0 := fun h => (Finset.mem_filter.mp hα).2 (Fin.ext h)
              omega⟩
            else ⟨(α j).val, by
              have hsum := (Finset.mem_filter.mp (Finset.mem_filter.mp hα).1).2
              have h0_pos : 1 ≤ (α 0).val := Nat.pos_of_ne_zero fun h => (Finset.mem_filter.mp hα).2 (Fin.ext h)
              have h0j : (α 0).val + (α j).val ≤ ∑ k : Fin (n + 1), (α k).val := by
                have hsub : ({0, j} : Finset (Fin (n + 1))) ⊆ Finset.univ := Finset.subset_univ _
                have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : Fin (n + 1) => (α k).val)
                  hsub fun _ _ _ => Nat.zero_le _
                rw [Finset.sum_pair (Ne.symm hj0)] at hle
                exact hle
              omega⟩) ?_ ?_ ?_
        · intro α hα
          have hsum := (Finset.mem_filter.mp (Finset.mem_filter.mp hα).1).2
          have h0_pos : 1 ≤ (α 0).val := Nat.pos_of_ne_zero fun h => (Finset.mem_filter.mp hα).2 (Fin.ext h)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [Fin.sum_univ_succ] at hsum ⊢
          simp only [dite_true, Fin.succ_ne_zero, dite_false]
          omega
        · intro α₁ hα₁ α₂ hα₂ heq
          have h1_pos : 1 ≤ (α₁ 0).val := Nat.pos_of_ne_zero fun h => (Finset.mem_filter.mp hα₁).2 (Fin.ext h)
          have h2_pos : 1 ≤ (α₂ 0).val := Nat.pos_of_ne_zero fun h => (Finset.mem_filter.mp hα₂).2 (Fin.ext h)
          funext j
          have hj := congrArg Fin.val (congrFun heq j)
          by_cases hj0 : j = 0
          · subst hj0
            simp only [dite_true] at hj
            exact Fin.ext (by omega)
          · simp only [dif_neg hj0] at hj
            exact Fin.ext hj
        · intro β hβ
          have hsum := (Finset.mem_filter.mp hβ).2
          let α : Fin (n + 1) → Fin (d + 2) := fun j =>
            if j = 0 then ⟨(β 0).val + 1, by omega⟩
            else ⟨(β j).val, by omega⟩
          refine ⟨α, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [Fin.sum_univ_succ] at hsum ⊢
              simp only [α, ite_true, Fin.succ_ne_zero, ite_false]
              omega
            · intro h0
              have := congrArg Fin.val h0
              simp [α] at this
          · funext j
            by_cases hj0 : j = 0
            · subst hj0; ext; simp [α]
            · ext; simp [α, hj0]
      change S.card = (n + 1 + (d + 1)).choose (d + 1)
      rw [hcard_split, hS0, hS1]
      rw [show n + 1 + (d + 1) = (n + d + 1) + 1 by omega, Nat.choose_succ_succ]
      rw [show n + (d + 1) = n + d + 1 by omega, show n + 1 + d = n + d + 1 by omega]
      ring

theorem solution : type_of% @OMA.S_arxiv_2103_05618.main := by
  classical
  intro K _ n r d V _ f hf i
  by_cases hV : V.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hV
    let A : Finset (Fin n → Fin (d + 1)) :=
      Finset.univ.filter fun α => (∑ j : Fin n, (α j).val) ≤ d
    let g : (Fin n → Fin (d + 1)) → (V → K) := fun α x => ∏ j : Fin n, (x.val j) ^ (α j).val
    have hsub : Submodule.span K (Set.range (flatteningColumn (V := V) f i)) ≤
        Submodule.span K (g '' (A : Set (Fin n → Fin (d + 1)))) := by
      rw [Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      have hfun : flatteningColumn (V := V) f i y =
          ∑ m ∈ f.support,
            (coeff m f * ∏ a ∈ Finset.univ.erase i, ∏ j : Fin n,
              ((Fin.insertNth (α := fun _ => V) i ⟨x₀, hx₀⟩ y a).val j) ^ m (a, j)) •
            fun x : V => ∏ j : Fin n, (x.val j) ^ m (i, j) := by
        funext x
        simp only [flatteningColumn, eval_eq', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_assoc]
        congr 1
        rw [Fintype.prod_prod_type, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun a ha => ?_
          have hai : a ≠ i := (Finset.mem_erase.mp ha).1
          obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hai
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [← hq, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
        · refine Finset.prod_congr rfl fun j _ => ?_
          simp [Fin.insertNth_apply_same]
      rw [hfun]
      refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
      have hm_deg : ∑ j : Fin n, m (i, j) ≤ d := by
        have htot : m.sum (fun _ e => e) ≤ d := (Finset.le_sup hm).trans hf
        rw [Finsupp.sum] at htot
        have hsub_s : (Finset.univ.filter fun j : Fin n => m (i, j) ≠ 0).image (fun j => (i, j)) ⊆
            m.support := by
          intro p hp
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
          exact Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp hj).2
        have hsum_le : ∑ j ∈ Finset.univ.filter (fun j : Fin n => m (i, j) ≠ 0), m (i, j) ≤
            ∑ p ∈ m.support, m p := by
          rw [← Finset.sum_image (f := fun p => m p) (fun j₁ _ j₂ _ h => (Prod.mk.inj h).2)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_s fun _ _ _ => Nat.zero_le _
        have hsum_eq : ∑ j : Fin n, m (i, j) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => m (i, j) ≠ 0), m (i, j) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
          exact hj
        omega
      let α : Fin n → Fin (d + 1) := fun j => ⟨m (i, j), by
        have hle : m (i, j) ≤ ∑ k : Fin n, m (i, k) :=
          Finset.single_le_sum (f := fun k : Fin n => m (i, k)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega⟩
      have hαA : α ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_deg⟩
      exact Submodule.subset_span ⟨α, hαA, rfl⟩
    let _ : Module.Finite K (Submodule.span K (g '' (A : Set (Fin n → Fin (d + 1))))) :=
      Module.Finite.span_of_finite K ((A.finite_toSet).image g)
    have hfin_le : Module.finrank K (Submodule.span K (Set.range (flatteningColumn (V := V) f i))) ≤
        Module.finrank K (Submodule.span K (g '' (A : Set (Fin n → Fin (d + 1))))) :=
      Submodule.finrank_mono hsub
    refine hfin_le.trans ?_
    have hfin_span : Module.finrank K (Submodule.span K (g '' (A : Set (Fin n → Fin (d + 1))))) ≤
        (A.image g).card := by
      have himg : (g '' (A : Set (Fin n → Fin (d + 1)))) = ((A.image g : Finset (V → K)) : Set (V → K)) := by
        simp [Finset.coe_image]
      rw [himg]
      have hcard := finrank_span_le_card (R := K) (s := ((A.image g : Finset (V → K)) : Set (V → K)))
      simpa [Nat.card_coe_set_eq] using hcard
    exact hfin_span.trans (Finset.card_image_le.trans (card_deg_le n d).le)
  · let _ : IsEmpty V := ⟨fun ⟨x, hx⟩ => hV ⟨x, hx⟩⟩
    have hsub : Subsingleton (Submodule.span K (Set.range (flatteningColumn (V := V) f i))) :=
      inferInstance
    rw [Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le _

end OMA.P_arxiv_2103_05618

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_05618.main :=
  OMA.P_arxiv_2103_05618.solution
