import OMAStatements.S_mo_471764
import Mathlib

namespace Mo471764Aux

open OMA.S_mo_471764

/-- The principal right ideal `x * R`. -/
def rightPrincipal {R : Type} [Ring R] (x : R) : Submodule Rᵐᵒᵖ R where
  carrier := { y : R | ∃ r : R, y = x * r }
  add_mem' := by
    rintro _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩
    exact ⟨r₁ + r₂, (mul_add x r₁ r₂).symm⟩
  zero_mem' := ⟨0, (mul_zero x).symm⟩
  smul_mem' := by
    rintro s _ ⟨r, rfl⟩
    exact ⟨r * s.unop, by change (x * r) * s.unop = x * (r * s.unop); rw [mul_assoc]⟩

lemma mem_rightPrincipal_self {R : Type} [Ring R] (x : R) : x ∈ rightPrincipal x :=
  ⟨1, (mul_one x).symm⟩

lemma rightPrincipal_le_of_mem {R : Type} [Ring R] {I : Submodule Rᵐᵒᵖ R} {x : R} (hx : x ∈ I) :
    rightPrincipal x ≤ I := by
  rintro _ ⟨r, rfl⟩
  exact I.smul_mem (MulOpposite.op r) hx

lemma rightPrincipal_ne_bot {R : Type} [Ring R] {x : R} (hx : x ≠ 0) :
    rightPrincipal x ≠ ⊥ := by
  intro h
  have hmem : x ∈ (⊥ : Submodule Rᵐᵒᵖ R) := h ▸ mem_rightPrincipal_self x
  exact hx ((Submodule.mem_bot Rᵐᵒᵖ).mp hmem)

/-- A nonzero right ideal `U` is uniform if any two nonzero sub-ideals intersect nontrivially. -/
def IsUniform {R : Type} [Ring R] (U : Submodule Rᵐᵒᵖ R) : Prop :=
  U ≠ ⊥ ∧ ∀ A B : Submodule Rᵐᵒᵖ R, A ≤ U → B ≤ U → A ≠ ⊥ → B ≠ ⊥ → A ⊓ B ≠ ⊥

/-- In a ring of finite right uniform dimension, every nonzero right ideal contains a uniform
right ideal. -/
lemma exists_uniform_le {R : Type} [Ring R] (hdim : HasFiniteRightUniformDim R)
    (K : Submodule Rᵐᵒᵖ R) (hK : K ≠ ⊥) :
    ∃ U : Submodule Rᵐᵒᵖ R, U ≤ K ∧ IsUniform U := by
  by_contra hno
  push Not at hno
  -- Every nonzero sub-ideal M ≤ K splits into two disjoint nonzero sub-ideals A, B ≤ M
  have hsplit : ∀ M : Submodule Rᵐᵒᵖ R, M ≤ K → M ≠ ⊥ →
      ∃ A B : Submodule Rᵐᵒᵖ R, A ≤ M ∧ B ≤ M ∧ A ≠ ⊥ ∧ B ≠ ⊥ ∧ A ⊓ B = ⊥ := by
    intro M hMK hMne
    have hnotU : ¬ IsUniform M := hno M hMK
    unfold IsUniform at hnotU
    push Not at hnotU
    exact hnotU hMne
  -- Recursively build pairs (J n, M n) with J n ≤ M n, M (n+1) ≤ M n, J n ⊓ M (n+1) = ⊥
  let step : { M : Submodule Rᵐᵒᵖ R // M ≤ K ∧ M ≠ ⊥ } →
      Submodule Rᵐᵒᵖ R × { M : Submodule Rᵐᵒᵖ R // M ≤ K ∧ M ≠ ⊥ } := fun cur =>
    let A := Classical.choose (hsplit cur.1 cur.2.1 cur.2.2)
    let hA := Classical.choose_spec (hsplit cur.1 cur.2.1 cur.2.2)
    let B := Classical.choose hA
    let hB := Classical.choose_spec hA
    (A, ⟨B, le_trans hB.2.1 cur.2.1, hB.2.2.2.1⟩)
  let seq : ℕ → { M : Submodule Rᵐᵒᵖ R // M ≤ K ∧ M ≠ ⊥ } :=
    Nat.rec ⟨K, le_refl K, hK⟩ (fun _ cur => (step cur).2)
  let J : ℕ → Submodule Rᵐᵒᵖ R := fun n => (step (seq n)).1
  have hJ_ne : ∀ n, J n ≠ ⊥ := fun n =>
    (Classical.choose_spec (Classical.choose_spec (hsplit (seq n).1 (seq n).2.1 (seq n).2.2))).2.2.1
  have hJ_le : ∀ n, J n ≤ (seq n).1 := fun n =>
    (Classical.choose_spec (Classical.choose_spec (hsplit (seq n).1 (seq n).2.1 (seq n).2.2))).1
  have hseq_succ_le : ∀ n, (seq (n + 1)).1 ≤ (seq n).1 := fun n =>
    (Classical.choose_spec (Classical.choose_spec (hsplit (seq n).1 (seq n).2.1 (seq n).2.2))).2.1
  have hJ_disj_next : ∀ n, J n ⊓ (seq (n + 1)).1 = ⊥ := fun n =>
    (Classical.choose_spec (Classical.choose_spec (hsplit (seq n).1 (seq n).2.1 (seq n).2.2))).2.2.2.2
  have hseq_anti : ∀ {k n : ℕ}, k ≤ n → (seq n).1 ≤ (seq k).1 := by
    intro k n hkn
    induction hkn with
    | refl => exact le_refl _
    | step _ ih => exact le_trans (hseq_succ_le _) ih
  -- In fact (seq n) ⊓ (⨆ k < n, J k) = ⊥ for all n!
  have hdisj : ∀ n : ℕ, (seq n).1 ⊓ (⨆ (k : ℕ) (_ : k < n), J k) = ⊥ := by
    intro n
    induction n with
    | zero =>
      have : (⨆ (k : ℕ) (_ : k < 0), J k) = ⊥ := by simp
      rw [this, inf_bot_eq]
    | succ m ih =>
      -- Rewrite ⨆ k < m + 1, J k = (⨆ k < m, J k) ⊔ J m
      have hsup : (⨆ (k : ℕ) (_ : k < m + 1), J k) = (⨆ (k : ℕ) (_ : k < m), J k) ⊔ J m := by
        apply le_antisymm
        · refine iSup₂_le (fun k hk => ?_)
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · exact le_sup_of_le_left (le_iSup₂_of_le k hlt (le_refl _))
          · exact le_sup_right
        · refine sup_le (iSup₂_le (fun k hk => le_iSup₂_of_le k (Nat.lt_succ_of_lt hk) (le_refl _)))
            (le_iSup₂_of_le m (Nat.lt_succ_self m) (le_refl _))
      rw [hsup, eq_bot_iff]
      intro x hx
      rcases hx with ⟨hx_s, hx_sup⟩
      rcases Submodule.mem_sup.mp hx_sup with ⟨u, hu, v, hv, huv⟩
      -- x ∈ seq (m+1) ≤ seq m, v ∈ J m ≤ seq m, so u = x - v ∈ seq m ∩ (⨆ k < m, J k) = ⊥!
      have hx_m : x ∈ (seq m).1 := hseq_succ_le m hx_s
      have hv_m : v ∈ (seq m).1 := hJ_le m hv
      have hu_m : u ∈ (seq m).1 := by
        have : u = x - v := by rw [← huv]; abel
        rw [this]; exact (seq m).1.sub_mem hx_m hv_m
      have hu_bot : u ∈ (⊥ : Submodule Rᵐᵒᵖ R) := ih ▸ ⟨hu_m, hu⟩
      have hu0 : u = 0 := (Submodule.mem_bot Rᵐᵒᵖ).mp hu_bot
      have hxv : x = v := by rw [← huv, hu0, zero_add]
      have hx_inf : x ∈ J m ⊓ (seq (m + 1)).1 := ⟨hxv ▸ hv, hx_s⟩
      rw [hJ_disj_next m] at hx_inf
      exact hx_inf
  apply hdim
  refine ⟨J, hJ_ne, fun n => ?_⟩
  rw [eq_bot_iff]
  have hle : J n ⊓ (⨆ (k : ℕ) (_ : k < n), J k) ≤ (seq n).1 ⊓ (⨆ (k : ℕ) (_ : k < n), J k) :=
    inf_le_inf_right _ (hJ_le n)
  rw [hdisj n] at hle
  exact hle

/-- In a semiprime ring, every nonzero right ideal contains an element `z` with `z * z ≠ 0`. -/
lemma exists_sq_ne_zero {R : Type} [Ring R] (hsemi : IsSemiprime R)
    (U : Submodule Rᵐᵒᵖ R) (hU : U ≠ ⊥) :
    ∃ z ∈ U, z * z ≠ 0 := by
  by_contra hall
  push Not at hall
  have hzero : ∀ a ∈ U, a = 0 := by
    intro a ha
    apply hsemi a
    intro r
    -- Show (a * r * a) * s * (a * r * a) = 0 for all s
    apply hsemi (a * r * a)
    intro s
    have hsq : ∀ t : R, a * t * (a * t) = 0 := fun t =>
      hall (a * t) (U.smul_mem (MulOpposite.op t) ha)
    have hlin : a * r * a * s + a * s * a * r = 0 := by
      have h1 := hsq (r + s)
      have h2 := hsq r
      have h3 := hsq s
      have hexp : a * (r + s) * (a * (r + s)) =
          a * r * (a * r) + a * s * (a * s) + (a * r * a * s + a * s * a * r) := by
        noncomm_ring
      rw [hexp, h2, h3, zero_add, zero_add] at h1
      exact h1
    have hmul := congrArg (· * (a * r)) hlin
    simp only [zero_mul, add_mul] at hmul
    have hterm2 : a * s * a * r * (a * r) = 0 := by
      have h2 := hsq r
      calc a * s * a * r * (a * r) = a * s * (a * r * (a * r)) := by noncomm_ring
        _ = a * s * 0 := by rw [h2]
        _ = 0 := mul_zero _
    rw [hterm2, add_zero] at hmul
    calc a * r * a * s * (a * r * a) = (a * r * a * s * (a * r)) * a := by noncomm_ring
      _ = 0 * a := by rw [hmul]
      _ = 0 := zero_mul _
  apply hU
  rw [eq_bot_iff]
  intro a ha
  exact (Submodule.mem_bot Rᵐᵒᵖ).mpr (hzero a ha)

/-- For a uniform right ideal `U` and `z ∈ U` with `z * z ≠ 0`, `U ⊓ rAnn z = ⊥` (hence
`rightPrincipal z ⊓ rAnn z = ⊥`). -/
lemma uniform_inf_rAnn_eq_bot {R : Type} [Ring R] (hns : IsRightNonsingular R)
    {U : Submodule Rᵐᵒᵖ R} (hU : IsUniform U) {z : R} (hzU : z ∈ U) (hz2 : z * z ≠ 0) :
    U ⊓ rAnn z = ⊥ := by
  by_contra hne
  -- Show rAnn (z * z) is essential in R, contradicting right nonsingularity!
  have hess : IsEssentialRightIdeal (rAnn (z * z)) := by
    intro W hW
    -- Consider z * W as a right ideal inside U
    let zW : Submodule Rᵐᵒᵖ R :=
      { carrier := { x : R | ∃ w ∈ W, x = z * w }
        add_mem' := by rintro _ _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, rfl⟩; exact ⟨w₁ + w₂, W.add_mem hw₁ hw₂, (mul_add z w₁ w₂).symm⟩
        zero_mem' := ⟨0, W.zero_mem, (mul_zero z).symm⟩
        smul_mem' := by
          rintro r _ ⟨w, hw, rfl⟩
          exact ⟨w * r.unop, W.smul_mem r hw, by change z * w * r.unop = z * (w * r.unop); rw [mul_assoc]⟩ }
    by_cases hzW0 : zW = ⊥
    · -- Then z * w = 0 for all w ∈ W, so W ≤ rAnn (z * z)
      have hWle : W ≤ rAnn (z * z) := by
        intro w hw
        have hmem : z * w ∈ (⊥ : Submodule Rᵐᵒᵖ R) := hzW0 ▸ ⟨w, hw, rfl⟩
        have hzw : z * w = 0 := (Submodule.mem_bot Rᵐᵒᵖ).mp hmem
        change z * z * w = 0
        rw [mul_assoc, hzw, mul_zero]
      rw [inf_eq_right.mpr hWle]
      exact hW
    · have hzW_le_U : zW ≤ U := by
        rintro _ ⟨w, _, rfl⟩
        exact U.smul_mem (MulOpposite.op w) hzU
      have hint_ne : zW ⊓ (U ⊓ rAnn z) ≠ ⊥ :=
        hU.2 zW (U ⊓ rAnn z) hzW_le_U inf_le_left hzW0 hne
      obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hint_ne
      rcases hx_mem with ⟨⟨w, hwW, rfl⟩, ⟨_, hzw0⟩⟩
      have hw_ne : w ≠ 0 := fun hw0 => hx_ne (by rw [hw0, mul_zero])
      have hw_ann : w ∈ rAnn (z * z) := by
        change z * z * w = 0
        rw [mul_assoc]
        exact hzw0
      intro hbot
      have hw_bot : w ∈ (⊥ : Submodule Rᵐᵒᵖ R) := hbot ▸ ⟨hw_ann, hwW⟩
      exact hw_ne ((Submodule.mem_bot Rᵐᵒᵖ).mp hw_bot)
  exact hz2 (hns (z * z) hess)

/-- Every nonzero right ideal `K` contains a nonzero `z ∈ K` with `rightPrincipal z ⊓ rAnn z = ⊥`. -/
lemma exists_clean_elem {R : Type} [Ring R]
    (hsemi : IsSemiprime R) (hns : IsRightNonsingular R) (hdim : HasFiniteRightUniformDim R)
    (K : Submodule Rᵐᵒᵖ R) (hK : K ≠ ⊥) :
    ∃ z ∈ K, z ≠ 0 ∧ rightPrincipal z ⊓ rAnn z = ⊥ := by
  obtain ⟨U, hUK, hU⟩ := exists_uniform_le hdim K hK
  obtain ⟨z, hzU, hz2⟩ := exists_sq_ne_zero hsemi U hU.1
  have hz_ne : z ≠ 0 := fun h => hz2 (by rw [h, zero_mul])
  have hinf := uniform_inf_rAnn_eq_bot hns hU hzU hz2
  refine ⟨z, hUK hzU, hz_ne, ?_⟩
  rw [eq_bot_iff]
  exact le_trans (inf_le_inf_right _ (rightPrincipal_le_of_mem hzU)) (le_of_eq hinf)

end Mo471764Aux

open OMA.S_mo_471764 Mo471764Aux

theorem OMA.solution : type_of% @OMA.S_mo_471764.main := by
  intro R _ hsemi hns hdim I hI
  by_contra hno
  push Not at hno
  -- Build a structure of partial chains z : Fin n → R inside I satisfying:
  -- (1) ∀ i, z i ∈ I ∧ z i ≠ 0 ∧ rightPrincipal (z i) ⊓ rAnn (z i) = ⊥
  -- (2) ∀ i j, i < j → z i * z j = 0
  -- (3) ∀ j, rightPrincipal (z j) ⊓ (⨆ i < j, rightPrincipal (z i)) = ⊥
  -- Actually, even simpler: build an infinite sequence z : ℕ → R by strong recursion!
  -- Better: define a state for length n: a function `z : Fin n → R` with those 3 properties,
  -- then extend `n → n + 1`!
  let Good (n : ℕ) (z : Fin n → R) : Prop :=
    (∀ i, z i ∈ I ∧ z i ≠ 0 ∧ rightPrincipal (z i) ⊓ rAnn (z i) = ⊥) ∧
    (∀ i j : Fin n, i.1 < j.1 → z i * z j = 0) ∧
    (∀ j : Fin n, rightPrincipal (z j) ⊓ (⨆ (i : Fin n) (_ : i.1 < j.1), rightPrincipal (z i)) = ⊥)
  have hextend : ∀ n (z : Fin n → R), Good n z →
      ∃ w ∈ I, w ≠ 0 ∧ rightPrincipal w ⊓ rAnn w = ⊥ ∧
        (∀ i : Fin n, z i * w = 0) ∧
        rightPrincipal w ⊓ (⨆ i : Fin n, rightPrincipal (z i)) = ⊥ := by
    intro n z ⟨h1, h2, h3⟩
    set y : R := ∑ i : Fin n, z i
    have hyI : y ∈ I := I.sum_mem (fun i _ => (h1 i).1)
    set K : Submodule Rᵐᵒᵖ R := I ⊓ rAnn y
    have hK_ne : K ≠ ⊥ := hno y hyI
    -- Show: for every r : R, y * r = 0 → ∀ i, z i * r = 0
    have hrAnn_split : ∀ r : R, y * r = 0 → ∀ i : Fin n, z i * r = 0 := by
      intro r hr
      -- Prove by strong induction on (n - 1 - i) (from top down!)
      suffices h : ∀ m : ℕ, m ≤ n → ∀ i : Fin n, n - m ≤ i.1 → z i * r = 0 by
        intro i; exact h n (le_refl n) i (by omega)
      intro m hm
      induction m with
      | zero => intro i hi; omega
      | succ k ih =>
        intro i hi
        by_cases hlt : n - k ≤ i.1
        · exact ih (Nat.le_of_succ_le hm) i hlt
        · have hieq : i.1 = n - (k + 1) := by omega
          -- Sum over j > i is 0 by ih, so z i * r = - ∑ j < i, z j * r ∈ rightPrincipal (z i) ⊓ ⨆ j < i, rightPrincipal (z j) = ⊥
          have hsum_eq : ∑ j : Fin n, z j * r = 0 := by
            rw [← Finset.sum_mul]; exact hr
          have htop0 : ∀ j : Fin n, i.1 < j.1 → z j * r = 0 := fun j hj =>
            ih (Nat.le_of_succ_le hm) j (by omega)
          have hsum_le : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < i.1), z j * r) + z i * r = 0 := by
            rw [← hsum_eq]
            have hsplit : ∑ j : Fin n, z j * r =
                (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < i.1), z j * r) +
                (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.1 < i.1), z j * r) :=
              (Finset.sum_filter_add_sum_filter_not _ _ _).symm
            rw [hsplit]
            congr 1
            symm
            rw [Finset.sum_eq_single i]
            · intro j hj hne
              have hge : ¬ j.1 < i.1 := (Finset.mem_filter.mp hj).2
              have hgt : i.1 < j.1 := lt_of_le_of_ne (Nat.le_of_not_lt hge) (fun h => hne (Fin.ext h.symm))
              exact htop0 j hgt
            · intro hi_not
              exfalso; apply hi_not
              simp
          have hmem_sup : -(z i * r) ∈ ⨆ (j : Fin n) (_ : j.1 < i.1), rightPrincipal (z j) := by
            have heq' : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < i.1), z j * r = -(z i * r) :=
              eq_neg_of_add_eq_zero_left hsum_le
            rw [← heq']
            refine Submodule.sum_mem _ (fun j hj => ?_)
            have hjlt : j.1 < i.1 := (Finset.mem_filter.mp hj).2
            exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hjlt ⟨r, rfl⟩)
          have hmem_sup' : z i * r ∈ ⨆ (j : Fin n) (_ : j.1 < i.1), rightPrincipal (z j) := by
            simpa using (⨆ (j : Fin n) (_ : j.1 < i.1), rightPrincipal (z j)).neg_mem hmem_sup
          have hmem_inf : z i * r ∈ rightPrincipal (z i) ⊓
              (⨆ (j : Fin n) (_ : j.1 < i.1), rightPrincipal (z j)) := ⟨⟨r, rfl⟩, hmem_sup'⟩
          rw [h3 i] at hmem_inf
          exact (Submodule.mem_bot Rᵐᵒᵖ).mp hmem_inf
    -- Show: (⨆ i, rightPrincipal (z i)) ⊓ K = ⊥
    have hsup_disj_K : (⨆ i : Fin n, rightPrincipal (z i)) ⊓ K = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hx_sup, hx_K⟩
      have hx_ann : ∀ i : Fin n, z i * x = 0 := hrAnn_split x hx_K.2
      -- Write x = ∑ i, z i * r i
      have hex_rep : ∃ r : Fin n → R, x = ∑ i : Fin n, z i * r i := by
        have hsup_eq : (⨆ i : Fin n, rightPrincipal (z i)) =
            Finset.univ.sup (fun i : Fin n => rightPrincipal (z i)) := by
          simp [Finset.sup_eq_iSup]
        rw [hsup_eq] at hx_sup
        have hmem_fin : ∀ (s : Finset (Fin n)) (u : R),
            u ∈ s.sup (fun i : Fin n => rightPrincipal (z i)) →
            ∃ r : Fin n → R, u = ∑ i ∈ s, z i * r i := by
          classical
          intro s
          induction s using Finset.induction_on with
          | empty =>
            intro u hu
            simp only [Finset.sup_empty, Submodule.mem_bot] at hu
            exact ⟨fun _ => 0, by simp [hu]⟩
          | insert a s ha ih =>
            intro u hu
            rw [Finset.sup_insert] at hu
            rcases Submodule.mem_sup.mp hu with ⟨u₁, ⟨ra, rfl⟩, u₂, hu₂, rfl⟩
            obtain ⟨r, rfl⟩ := ih u₂ hu₂
            refine ⟨fun i => if i = a then ra else r i, ?_⟩
            rw [Finset.sum_insert ha]
            simp only [↓reduceIte]
            congr 1
            refine Finset.sum_congr rfl (fun i hi => ?_)
            have hne : i ≠ a := fun h => ha (h ▸ hi)
            simp [hne]
        exact hmem_fin Finset.univ x hx_sup
      obtain ⟨r, rfl⟩ := hex_rep
      -- Prove z i * r i = 0 for all i by strong induction on i.1
      have hterm0 : ∀ m : ℕ, ∀ i : Fin n, i.1 < m → z i * r i = 0 := by
        intro m
        induction m with
        | zero => intro i hi; omega
        | succ k ih =>
          intro i hi
          by_cases hlt : i.1 < k
          · exact ih i hlt
          · have hieq : i.1 = k := by omega
            have hzi_sum : z i * (∑ j : Fin n, z j * r j) = 0 := hx_ann i
            rw [Finset.mul_sum] at hzi_sum
            have hsum_single : ∑ j : Fin n, z i * (z j * r j) = z i * (z i * r i) := by
              rw [Finset.sum_eq_single i]
              · intro j _ hne
                rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hjlt | hjgt
                · rw [ih j (by omega), mul_zero]
                · rw [← mul_assoc, h2 i j hjgt, zero_mul]
              · intro hi'; exact absurd (Finset.mem_univ i) hi'
            rw [hsum_single] at hzi_sum
            have hmem_inf : z i * r i ∈ rightPrincipal (z i) ⊓ rAnn (z i) :=
              ⟨⟨r i, rfl⟩, hzi_sum⟩
            rw [(h1 i).2.2] at hmem_inf
            exact (Submodule.mem_bot Rᵐᵒᵖ).mp hmem_inf
      have hx0 : ∑ i : Fin n, z i * r i = 0 :=
        Finset.sum_eq_zero (fun i _ => hterm0 n i i.2)
      exact (Submodule.mem_bot Rᵐᵒᵖ).mpr hx0
    -- Pick clean nonzero w ∈ K
    obtain ⟨w, hwK, hw_ne, hw_clean⟩ := exists_clean_elem hsemi hns hdim K hK_ne
    refine ⟨w, hwK.1, hw_ne, hw_clean, hrAnn_split w hwK.2, ?_⟩
    rw [eq_bot_iff]
    have hle : rightPrincipal w ⊓ (⨆ i : Fin n, rightPrincipal (z i)) ≤
        (⨆ i : Fin n, rightPrincipal (z i)) ⊓ K := by
      rw [inf_comm]
      exact inf_le_inf_left _ (rightPrincipal_le_of_mem hwK)
    rw [hsup_disj_K] at hle
    exact hle
  -- Now build an infinite sequence of states by Nat.rec and contradict HasFiniteRightUniformDim R!
  let State (n : ℕ) := { z : Fin n → R // Good n z }
  let init : State 0 := ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
  let next : ∀ n, State n → State (n + 1) := fun n ⟨z, hz⟩ =>
    let w := Classical.choose (hextend n z hz)
    let hw := Classical.choose_spec (hextend n z hz)
    ⟨Fin.snoc z w, by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa [Fin.snoc_last] using ⟨hw.1, hw.2.1, hw.2.2.1⟩
        · intro j; simpa [Fin.snoc_castSucc] using hz.1 j
      · intro i j
        refine Fin.lastCases ?_ ?_ j
        · refine Fin.lastCases ?_ ?_ i
          · intro hlt; simp at hlt
          · intro i' _; simpa [Fin.snoc_last, Fin.snoc_castSucc] using hw.2.2.2.1 i'
        · intro j'
          refine Fin.lastCases ?_ ?_ i
          · intro hlt; exfalso; have := j'.2; simp at hlt; omega
          · intro i' hlt
            simpa [Fin.snoc_castSucc] using hz.2.1 i' j' hlt
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp only [Fin.snoc_last]
          have hsup_eq : (⨆ (i : Fin (n + 1)) (_ : i.1 < (Fin.last n).1), rightPrincipal (Fin.snoc z w i)) =
              ⨆ i : Fin n, rightPrincipal (z i) := by
            apply le_antisymm
            · refine iSup₂_le (fun i hi => ?_)
              refine Fin.lastCases ?_ ?_ i hi
              · intro hlt; simp at hlt
              · intro i' _
                simpa [Fin.snoc_castSucc] using le_iSup (fun k : Fin n => rightPrincipal (z k)) i'
            · refine iSup_le (fun i => ?_)
              have hlt : (i.castSucc : Fin (n + 1)).1 < (Fin.last n).1 := i.2
              exact le_iSup₂_of_le (i.castSucc : Fin (n + 1)) hlt
                (le_of_eq (by simp [Fin.snoc_castSucc]))
          rw [hsup_eq]
          exact hw.2.2.2.2
        · intro j'
          simp only [Fin.snoc_castSucc]
          have hsup_eq : (⨆ (i : Fin (n + 1)) (_ : i.1 < (j'.castSucc : Fin (n + 1)).1), rightPrincipal (Fin.snoc z w i)) =
              ⨆ (i : Fin n) (_ : i.1 < j'.1), rightPrincipal (z i) := by
            apply le_antisymm
            · refine iSup₂_le (fun i hi => ?_)
              refine Fin.lastCases ?_ ?_ i hi
              · intro hlt; exfalso; have := j'.2; simp at hlt; omega
              · intro i' hlt
                simpa [Fin.snoc_castSucc] using le_iSup₂_of_le i' hlt (le_refl (rightPrincipal (z i')))
            · refine iSup₂_le (fun i hi => ?_)
              exact le_iSup₂_of_le (i.castSucc : Fin (n + 1)) hi
                (le_of_eq (by simp [Fin.snoc_castSucc]))
          rw [hsup_eq]
          exact hz.2.2 j'⟩
  let states : ∀ n, State n := Nat.rec init next
  have hcoh : ∀ (m n : ℕ) (h : m < n),
      (states n).1 ⟨m, h⟩ = (states (m + 1)).1 (Fin.last m) := by
    intro m n h
    induction n with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
      · have hsnoc : (states (k + 1)).1 ⟨m, h⟩ = (states k).1 ⟨m, hlt⟩ := by
          dsimp only [states, next]
          exact Fin.snoc_castSucc (α := fun _ => R) _ _ ⟨m, hlt⟩
        rw [hsnoc]
        exact ih hlt
      · rfl
  let elem : ℕ → R := fun m => (states (m + 1)).1 (Fin.last m)
  apply hdim
  refine ⟨fun m => rightPrincipal (elem m), ?_, ?_⟩
  · intro m
    exact rightPrincipal_ne_bot ((states (m + 1)).2.1 (Fin.last m)).2.1
  · intro n
    have hgoal := (states (n + 1)).2.2.2 (Fin.last n)
    have hsup_eq : (⨆ (i : Fin (n + 1)) (_ : i.1 < (Fin.last n).1), rightPrincipal ((states (n + 1)).1 i)) =
        ⨆ (k : ℕ) (_ : k < n), rightPrincipal (elem k) := by
      apply le_antisymm
      · refine iSup₂_le (fun i hi => ?_)
        have hik : i.1 < n := hi
        have heq : (states (n + 1)).1 i = elem i.1 := hcoh i.1 (n + 1) i.2
        rw [heq]
        exact le_iSup₂_of_le i.1 hik (le_refl _)
      · refine iSup₂_le (fun k hk => ?_)
        have heq : (states (n + 1)).1 ⟨k, Nat.lt_succ_of_lt hk⟩ = elem k :=
          hcoh k (n + 1) (Nat.lt_succ_of_lt hk)
        rw [← heq]
        exact le_iSup₂_of_le ⟨k, Nat.lt_succ_of_lt hk⟩ hk (le_refl _)
    rw [← hsup_eq]
    exact hgoal
