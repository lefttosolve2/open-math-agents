import OMAStatements.S_mo_327780

namespace OMA.S_mo_327780.Proof

open Filter Topology Set

private def box (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)

private def matBox (n : ℕ) : Set (Fin n → Fin n → ℝ) :=
  Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1))

private lemma isCompact_box (n : ℕ) : IsCompact (box n) :=
  isCompact_univ_pi fun _ => isCompact_Icc

private lemma isCompact_matBox (n : ℕ) : IsCompact (matBox n) :=
  isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

private lemma simplex_subset_box (n : ℕ) : simplex n ⊆ box n := by
  intro P hP i _
  refine ⟨hP.1 i, ?_⟩
  have hle : P i ≤ ∑ j, P j :=
    Finset.single_le_sum (fun j _ => hP.1 j) (Finset.mem_univ i)
  linarith [hP.2]

private lemma isClosed_simplex (n : ℕ) : IsClosed (simplex n) := by
  have h1 : IsClosed {P : Fin n → ℝ | ∀ i, 0 ≤ P i} := by
    have : {P : Fin n → ℝ | ∀ i, 0 ≤ P i} = ⋂ i : Fin n, {P | 0 ≤ P i} := by ext; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {P : Fin n → ℝ | ∑ i, P i = 1} :=
    isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
  exact h1.inter h2

private lemma isCompact_simplex (n : ℕ) : IsCompact (simplex n) :=
  (isCompact_box n).of_isClosed_subset (isClosed_simplex n) (simplex_subset_box n)

private lemma couplings_subset_matBox {n : ℕ} {P Q : Fin n → ℝ} (hP : P ∈ simplex n) :
    couplings P Q ⊆ matBox n := by
  intro π hπ i _ j _
  refine ⟨hπ.1 i j, ?_⟩
  have h1 : π i j ≤ ∑ k, π i k :=
    Finset.single_le_sum (fun k _ => hπ.1 i k) (Finset.mem_univ j)
  have h2 : P i ≤ 1 := (simplex_subset_box n hP i (Set.mem_univ i)).2
  linarith [hπ.2.1 i]

private lemma isClosed_couplings_pair (n : ℕ) (Q : Fin n → ℝ) :
    IsClosed {z : (Fin n → ℝ) × (Fin n → Fin n → ℝ) | z.2 ∈ couplings z.1 Q} := by
  have h1 : IsClosed {z : (Fin n → ℝ) × (Fin n → Fin n → ℝ) | ∀ i j, 0 ≤ z.2 i j} := by
    have : {z : (Fin n → ℝ) × (Fin n → Fin n → ℝ) | ∀ i j, 0 ≤ z.2 i j} =
        ⋂ i : Fin n, ⋂ j : Fin n, {z | 0 ≤ z.2 i j} := by ext; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd))
  have h2 : IsClosed {z : (Fin n → ℝ) × (Fin n → Fin n → ℝ) | ∀ i, ∑ j, z.2 i j = z.1 i} := by
    have : {z : (Fin n → ℝ) × (Fin n → Fin n → ℝ) | ∀ i, ∑ j, z.2 i j = z.1 i} =
        ⋂ i : Fin n, {z | ∑ j, z.2 i j = z.1 i} := by ext; simp
    rw [this]
    exact isClosed_iInter fun i =>
      isClosed_eq
        (continuous_finsetSum Finset.univ fun j _ =>
          (continuous_apply j).comp ((continuous_apply i).comp continuous_snd))
        ((continuous_apply i).comp continuous_fst)
  have h3 : IsClosed {z : (Fin n → ℝ) × (Fin n → Fin n → ℝ) | ∀ j, ∑ i, z.2 i j = Q j} := by
    have : {z : (Fin n → ℝ) × (Fin n → Fin n → ℝ) | ∀ j, ∑ i, z.2 i j = Q j} =
        ⋂ j : Fin n, {z | ∑ i, z.2 i j = Q j} := by ext; simp
    rw [this]
    exact isClosed_iInter fun j =>
      isClosed_eq
        (continuous_finsetSum Finset.univ fun i _ =>
          (continuous_apply j).comp ((continuous_apply i).comp continuous_snd))
        continuous_const
  exact h1.inter (h2.inter h3)

private lemma isClosed_couplings {n : ℕ} (P Q : Fin n → ℝ) : IsClosed (couplings P Q) :=
  (isClosed_couplings_pair n Q).preimage (continuous_const.prodMk continuous_id)

private lemma isCompact_couplings {n : ℕ} {P Q : Fin n → ℝ} (hP : P ∈ simplex n) :
    IsCompact (couplings P Q) :=
  (isCompact_matBox n).of_isClosed_subset (isClosed_couplings P Q) (couplings_subset_matBox hP)

private lemma couplings_nonempty {n : ℕ} {P Q : Fin n → ℝ}
    (hP : P ∈ simplex n) (hQ : Q ∈ simplex n) : (couplings P Q).Nonempty := by
  refine ⟨fun i j => P i * Q j, fun i j => mul_nonneg (hP.1 i) (hQ.1 j), fun i => ?_, fun j => ?_⟩
  · rw [← Finset.mul_sum, hQ.2, mul_one]
  · rw [← Finset.sum_mul, hP.2, one_mul]

private noncomputable def obj {n : ℕ} (p : ℝ) (π : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, cost p i j * π i j

private noncomputable def objReg {n : ℕ} (p ε : ℝ) (π : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (cost p i j * π i j + ε * (π i j * (Real.log (π i j) - 1)))

private lemma continuous_obj {n : ℕ} (p : ℝ) : Continuous (obj (n := n) p) := by
  unfold obj
  exact continuous_finsetSum Finset.univ fun i _ =>
    continuous_finsetSum Finset.univ fun j _ =>
      continuous_const.mul ((continuous_apply j).comp (continuous_apply i))

private lemma continuous_entTerm : Continuous (fun x : ℝ => x * (Real.log x - 1)) := by
  have : (fun x : ℝ => x * (Real.log x - 1)) = (fun x : ℝ => x * Real.log x - x) := by
    ext x; ring
  rw [this]
  exact Real.continuous_mul_log.sub continuous_id

private lemma continuous_objReg {n : ℕ} (p ε : ℝ) : Continuous (objReg (n := n) p ε) := by
  unfold objReg
  refine continuous_finsetSum Finset.univ fun i _ =>
    continuous_finsetSum Finset.univ fun j _ => ?_
  have hπij : Continuous (fun π : Fin n → Fin n → ℝ => π i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact (continuous_const.mul hπij).add (continuous_const.mul (continuous_entTerm.comp hπij))

private lemma entTerm_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    -1 ≤ x * (Real.log x - 1) ∧ x * (Real.log x - 1) ≤ 0 := by
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp
  · constructor
    · have hlog : 1 - x⁻¹ ≤ Real.log x := Real.one_sub_inv_le_log_of_pos hpos
      have hmul : x * (1 - x⁻¹) ≤ x * Real.log x := mul_le_mul_of_nonneg_left hlog hpos.le
      have hsimp : x * (1 - x⁻¹) = x - 1 := by field_simp [hpos.ne']
      linarith
    · have hlog : Real.log x ≤ 0 := Real.log_nonpos hpos.le hx1
      nlinarith

private lemma objReg_bounds {n : ℕ} {p ε : ℝ} (hε : 0 < ε) {P Q : Fin n → ℝ}
    (hP : P ∈ simplex n) {π : Fin n → Fin n → ℝ} (hπ : π ∈ couplings P Q) :
    obj p π - (n : ℝ) ^ 2 * ε ≤ objReg p ε π ∧ objReg p ε π ≤ obj p π := by
  have hbox := couplings_subset_matBox hP hπ
  have hterm : ∀ i j, -ε ≤ ε * (π i j * (Real.log (π i j) - 1)) ∧
      ε * (π i j * (Real.log (π i j) - 1)) ≤ 0 := by
    intro i j
    have hb := entTerm_bounds (hbox i (Set.mem_univ i) j (Set.mem_univ j)).1
      (hbox i (Set.mem_univ i) j (Set.mem_univ j)).2
    constructor
    · nlinarith
    · nlinarith
  have hsum_eq : objReg p ε π = obj p π + ∑ i, ∑ j, ε * (π i j * (Real.log (π i j) - 1)) := by
    simp only [objReg, obj, Finset.sum_add_distrib]
  rw [hsum_eq]
  constructor
  · have hlow : ∑ _i : Fin n, ∑ _j : Fin n, (-ε) ≤
        ∑ i : Fin n, ∑ j : Fin n, ε * (π i j * (Real.log (π i j) - 1)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hterm i j).1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlow
    nlinarith
  · have hhi : ∑ i : Fin n, ∑ j : Fin n, ε * (π i j * (Real.log (π i j) - 1)) ≤
        ∑ _i : Fin n, ∑ _j : Fin n, (0 : ℝ) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hterm i j).2
    simp only [Finset.sum_const_zero] at hhi
    linarith

private lemma exists_min_W {n : ℕ} (p : ℝ) {P Q : Fin n → ℝ}
    (hP : P ∈ simplex n) (hQ : Q ∈ simplex n) :
    ∃ π ∈ couplings P Q, obj p π = W p P Q ∧ IsMinOn (obj p) (couplings P Q) π := by
  obtain ⟨π, hπ, hmin⟩ :=
    (isCompact_couplings hP).exists_isMinOn (couplings_nonempty hP hQ) (continuous_obj p).continuousOn
  refine ⟨π, hπ, ?_, hmin⟩
  unfold W
  apply le_antisymm
  · refine le_csInf ⟨obj p π, π, hπ, rfl⟩ ?_
    rintro _ ⟨π', hπ', rfl⟩
    exact hmin hπ'
  · exact csInf_le ⟨obj p π, by rintro _ ⟨π', hπ', rfl⟩; exact hmin hπ'⟩ ⟨π, hπ, rfl⟩

private lemma exists_min_Wreg {n : ℕ} (p ε : ℝ) {P Q : Fin n → ℝ}
    (hP : P ∈ simplex n) (hQ : Q ∈ simplex n) :
    ∃ π ∈ couplings P Q, objReg p ε π = Wreg p ε P Q ∧ IsMinOn (objReg p ε) (couplings P Q) π := by
  obtain ⟨π, hπ, hmin⟩ :=
    (isCompact_couplings hP).exists_isMinOn (couplings_nonempty hP hQ)
      (continuous_objReg p ε).continuousOn
  refine ⟨π, hπ, ?_, hmin⟩
  unfold Wreg
  apply le_antisymm
  · refine le_csInf ⟨objReg p ε π, π, hπ, rfl⟩ ?_
    rintro _ ⟨π', hπ', rfl⟩
    exact hmin hπ'
  · exact csInf_le ⟨objReg p ε π, by rintro _ ⟨π', hπ', rfl⟩; exact hmin hπ'⟩ ⟨π, hπ, rfl⟩

private lemma W_le_obj {n : ℕ} (p : ℝ) {P Q : Fin n → ℝ}
    (hP : P ∈ simplex n) (hQ : Q ∈ simplex n) {π : Fin n → Fin n → ℝ} (hπ : π ∈ couplings P Q) :
    W p P Q ≤ obj p π := by
  obtain ⟨π₀, _, hW, hmin⟩ := exists_min_W p hP hQ
  rw [← hW]
  exact hmin hπ

private lemma Wreg_le_objReg {n : ℕ} (p ε : ℝ) {P Q : Fin n → ℝ}
    (hP : P ∈ simplex n) (hQ : Q ∈ simplex n) {π : Fin n → Fin n → ℝ} (hπ : π ∈ couplings P Q) :
    Wreg p ε P Q ≤ objReg p ε π := by
  obtain ⟨π₀, _, hW, hmin⟩ := exists_min_Wreg p ε hP hQ
  rw [← hW]
  exact hmin hπ

private lemma Wreg_le_W {n : ℕ} {p ε : ℝ} (hε : 0 < ε) {P Q : Fin n → ℝ}
    (hP : P ∈ simplex n) (hQ : Q ∈ simplex n) :
    Wreg p ε P Q ≤ W p P Q := by
  obtain ⟨π, hπ, hW, _⟩ := exists_min_W p hP hQ
  calc Wreg p ε P Q ≤ objReg p ε π := Wreg_le_objReg p ε hP hQ hπ
    _ ≤ obj p π := (objReg_bounds hε hP hπ).2
    _ = W p P Q := hW

private lemma mem_feasible_self {n : ℕ} {p c : ℝ} (hp : 1 ≤ p) (hc : 0 < c)
    {Q : Fin n → ℝ} (hQ : Q ∈ simplex n) : Q ∈ feasible p c Q := by
  refine ⟨hQ, ?_⟩
  let π : Fin n → Fin n → ℝ := fun i j => if i = j then Q i else 0
  have hπ : π ∈ couplings Q Q := by
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
    · by_cases h : i = j <;> simp [π, h, hQ.1]
    · simp [π]
    · simp [π]
  have hobj : obj p π = 0 := by
    unfold obj
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : i = j
    · subst h
      simp [π, cost, Real.zero_rpow (by linarith : p ≠ 0)]
    · simp [π, h]
  calc W p Q Q ≤ obj p π := W_le_obj p hQ hQ hπ
    _ = 0 := hobj
    _ ≤ c := hc.le

private lemma feasible_subset_feasibleReg {n : ℕ} {p ε c : ℝ} (hε : 0 < ε)
    {Q : Fin n → ℝ} (hQ : Q ∈ simplex n) :
    feasible p c Q ⊆ feasibleReg p ε c Q := by
  intro P hP
  exact ⟨hP.1, (Wreg_le_W hε hP.1 hQ).trans hP.2⟩

private lemma isCompact_feasible {n : ℕ} (p c : ℝ) {Q : Fin n → ℝ} (hQ : Q ∈ simplex n) :
    IsCompact (feasible p c Q) := by
  let S : Set ((Fin n → ℝ) × (Fin n → Fin n → ℝ)) :=
    {z | z.1 ∈ simplex n ∧ z.2 ∈ couplings z.1 Q ∧ obj p z.2 ≤ c}
  have hS_sub : S ⊆ simplex n ×ˢ matBox n := fun z hz =>
    ⟨hz.1, couplings_subset_matBox hz.1 hz.2.1⟩
  have hS_closed : IsClosed S :=
    ((isClosed_simplex n).preimage continuous_fst).inter
      ((isClosed_couplings_pair n Q).inter
        (isClosed_le ((continuous_obj p).comp continuous_snd) continuous_const))
  have hS_comp : IsCompact S :=
    ((isCompact_simplex n).prod (isCompact_matBox n)).of_isClosed_subset hS_closed hS_sub
  have heq : feasible p c Q = Prod.fst '' S := by
    ext P
    constructor
    · intro hP
      obtain ⟨π, hπ, hW, _⟩ := exists_min_W p hP.1 hQ
      exact ⟨(P, π), ⟨hP.1, hπ, hW.le.trans hP.2⟩, rfl⟩
    · rintro ⟨⟨P', π⟩, ⟨hP', hπ, hle⟩, rfl⟩
      exact ⟨hP', (W_le_obj p hP' hQ hπ).trans hle⟩
  rw [heq]
  exact hS_comp.image continuous_fst

private lemma isCompact_feasibleReg {n : ℕ} (p ε c : ℝ) {Q : Fin n → ℝ} (hQ : Q ∈ simplex n) :
    IsCompact (feasibleReg p ε c Q) := by
  let S : Set ((Fin n → ℝ) × (Fin n → Fin n → ℝ)) :=
    {z | z.1 ∈ simplex n ∧ z.2 ∈ couplings z.1 Q ∧ objReg p ε z.2 ≤ c}
  have hS_sub : S ⊆ simplex n ×ˢ matBox n := fun z hz =>
    ⟨hz.1, couplings_subset_matBox hz.1 hz.2.1⟩
  have hS_closed : IsClosed S :=
    ((isClosed_simplex n).preimage continuous_fst).inter
      ((isClosed_couplings_pair n Q).inter
        (isClosed_le ((continuous_objReg p ε).comp continuous_snd) continuous_const))
  have hS_comp : IsCompact S :=
    ((isCompact_simplex n).prod (isCompact_matBox n)).of_isClosed_subset hS_closed hS_sub
  have heq : feasibleReg p ε c Q = Prod.fst '' S := by
    ext P
    constructor
    · intro hP
      obtain ⟨π, hπ, hW, _⟩ := exists_min_Wreg p ε hP.1 hQ
      exact ⟨(P, π), ⟨hP.1, hπ, hW.le.trans hP.2⟩, rfl⟩
    · rintro ⟨⟨P', π⟩, ⟨hP', hπ, hle⟩, rfl⟩
      exact ⟨hP', (Wreg_le_objReg p ε hP' hQ hπ).trans hle⟩
  rw [heq]
  exact hS_comp.image continuous_fst

private lemma sInf_image_eq_of_isMinOn {α : Type*} {f : α → ℝ} {S : Set α} {x : α}
    (hx : x ∈ S) (hmin : IsMinOn f S x) : sInf (f '' S) = f x := by
  apply le_antisymm
  · exact csInf_le ⟨f x, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩ ⟨x, hx, rfl⟩
  · refine le_csInf ⟨f x, x, hx, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hmin hy

private lemma eventually_mem_open_of_minimizers {n : ℕ} {p c : ℝ} (hp : 1 ≤ p) (hc : 0 < c)
    {Q : Fin n → ℝ} (hQ : Q ∈ simplex n) {f : (Fin n → ℝ) → ℝ}
    (hf : ContinuousOn f (simplex n))
    {Pε : ℝ → (Fin n → ℝ)}
    (hPε : ∀ ε : ℝ, 0 < ε →
      Pε ε ∈ feasibleReg p ε c Q ∧ IsMinOn f (feasibleReg p ε c Q) (Pε ε))
    {U : Set (Fin n → ℝ)} (hU_open : IsOpen U)
    (hMU : {P | P ∈ feasible p c Q ∧ IsMinOn f (feasible p c Q) P} ⊆ U) :
    ∀ᶠ ε in 𝓝[>] 0, Pε ε ∈ U := by
  set M := {P | P ∈ feasible p c Q ∧ IsMinOn f (feasible p c Q) P}
  obtain ⟨Pstar, hPstar_feas, hPstar_min⟩ :=
    (isCompact_feasible p c hQ).exists_isMinOn ⟨Q, mem_feasible_self hp hc hQ⟩
      (hf.mono fun P hP => hP.1)
  have hf_le : ∀ ε : ℝ, 0 < ε → f (Pε ε) ≤ f Pstar := fun ε hε =>
    (hPε ε hε).2 (feasible_subset_feasibleReg hε hQ hPstar_feas)
  by_contra hnot
  have hne : ((𝓝[>] (0 : ℝ)) ⊓ Filter.principal {ε | Pε ε ∉ U}).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro s hs
    by_contra hdisj
    apply hnot
    filter_upwards [hs] with ε hεs
    by_contra hεU
    exact hdisj ⟨ε, hεs, hεU⟩
  let F : Filter ℝ := (𝓝[>] (0 : ℝ)) ⊓ Filter.principal {ε | Pε ε ∉ U}
  have : F.NeBot := hne
  have hF_pos : ∀ᶠ ε in F, 0 < ε :=
    Filter.mem_inf_of_left self_mem_nhdsWithin
  have hF_notU : ∀ᶠ ε in F, Pε ε ∉ U :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  let π_of : ℝ → (Fin n → Fin n → ℝ) := fun ε =>
    if hε : 0 < ε then
      Classical.choose (exists_min_Wreg p ε (hPε ε hε).1.1 hQ)
    else fun _ _ => 0
  have hπ_prop : ∀ ε : ℝ, 0 < ε →
      π_of ε ∈ couplings (Pε ε) Q ∧ objReg p ε (π_of ε) = Wreg p ε (Pε ε) Q := by
    intro ε hε
    simp only [π_of, dif_pos hε]
    have hspec := Classical.choose_spec (exists_min_Wreg p ε (hPε ε hε).1.1 hQ)
    exact ⟨hspec.1, hspec.2.1⟩
  let K : Set ((Fin n → ℝ) × (Fin n → Fin n → ℝ)) := simplex n ×ˢ matBox n
  have hK_comp : IsCompact K := (isCompact_simplex n).prod (isCompact_matBox n)
  let g : ℝ → (Fin n → ℝ) × (Fin n → Fin n → ℝ) := fun ε => (Pε ε, π_of ε)
  have hgK : Filter.map g F ≤ Filter.principal K := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    filter_upwards [hF_pos] with ε hε
    exact ⟨(hPε ε hε).1.1, couplings_subset_matBox (hPε ε hε).1.1 (hπ_prop ε hε).1⟩
  obtain ⟨⟨P₀, π₀⟩, hK₀, hcl⟩ := hK_comp.exists_clusterPt hgK
  have hP₀_notU : P₀ ∉ U := by
    have hcl_closed : IsClosed (Uᶜ ×ˢ (Set.univ : Set (Fin n → Fin n → ℝ))) :=
      hU_open.isClosed_compl.prod isClosed_univ
    have hmem : (P₀, π₀) ∈ Uᶜ ×ˢ (Set.univ : Set (Fin n → Fin n → ℝ)) := by
      rw [← hcl_closed.closure_eq, mem_closure_iff_clusterPt]
      refine hcl.mono (Filter.le_principal_iff.mpr ?_)
      rw [Filter.mem_map]
      filter_upwards [hF_notU] with ε hε
      exact ⟨hε, trivial⟩
    exact hmem.1
  have hπ₀_coup : π₀ ∈ couplings P₀ Q := by
    have hclosed := isClosed_couplings_pair n Q
    have hmem : (P₀, π₀) ∈ {z : (Fin n → ℝ) × (Fin n → Fin n → ℝ) | z.2 ∈ couplings z.1 Q} := by
      rw [← hclosed.closure_eq, mem_closure_iff_clusterPt]
      refine hcl.mono (Filter.le_principal_iff.mpr ?_)
      rw [Filter.mem_map]
      filter_upwards [hF_pos] with ε hε
      exact (hπ_prop ε hε).1
    exact hmem
  have hobj_le : obj p π₀ ≤ c := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    have hclosed : IsClosed {z : (Fin n → ℝ) × (Fin n → Fin n → ℝ) | obj p z.2 ≤ c + δ} :=
      isClosed_le ((continuous_obj p).comp continuous_snd) continuous_const
    have hF_small : ∀ᶠ ε in F, ε < δ / ((n : ℝ) ^ 2 + 1) := by
      have hpos_d : 0 < δ / ((n : ℝ) ^ 2 + 1) := div_pos hδ (by positivity)
      exact Filter.mem_inf_of_left
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hpos_d))
    have hmem : (P₀, π₀) ∈ {z : (Fin n → ℝ) × (Fin n → Fin n → ℝ) | obj p z.2 ≤ c + δ} := by
      rw [← hclosed.closure_eq, mem_closure_iff_clusterPt]
      refine hcl.mono (Filter.le_principal_iff.mpr ?_)
      rw [Filter.mem_map]
      filter_upwards [hF_pos, hF_small] with ε hε hsmall
      have hb := (objReg_bounds (p := p) hε (hPε ε hε).1.1 (hπ_prop ε hε).1).1
      have hWle : objReg p ε (π_of ε) ≤ c := (hπ_prop ε hε).2.le.trans (hPε ε hε).1.2
      have hmul : (n : ℝ) ^ 2 * ε ≤ δ := by
        have h1 : ε * ((n : ℝ) ^ 2 + 1) < δ :=
          (lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2 + 1)).mp hsmall
        nlinarith
      show obj p (π_of ε) ≤ c + δ
      linarith
    exact hmem
  have hP₀_feas : P₀ ∈ feasible p c Q :=
    ⟨hK₀.1, (W_le_obj p hK₀.1 hQ hπ₀_coup).trans hobj_le⟩
  have hfP₀_le : f P₀ ≤ f Pstar := by
    have hclosed_sub : IsClosed {P : Fin n → ℝ | P ∈ simplex n ∧ f P ≤ f Pstar} := by
      have heq : {P : Fin n → ℝ | P ∈ simplex n ∧ f P ≤ f Pstar} =
          simplex n ∩ f ⁻¹' Set.Iic (f Pstar) := rfl
      rw [heq]
      exact hf.preimage_isClosed_of_isClosed (isClosed_simplex n) isClosed_Iic
    have hclosed : IsClosed ({P : Fin n → ℝ | P ∈ simplex n ∧ f P ≤ f Pstar} ×ˢ
        (Set.univ : Set (Fin n → Fin n → ℝ))) :=
      hclosed_sub.prod isClosed_univ
    have hmem : (P₀, π₀) ∈ {P : Fin n → ℝ | P ∈ simplex n ∧ f P ≤ f Pstar} ×ˢ
        (Set.univ : Set (Fin n → Fin n → ℝ)) := by
      rw [← hclosed.closure_eq, mem_closure_iff_clusterPt]
      refine hcl.mono (Filter.le_principal_iff.mpr ?_)
      rw [Filter.mem_map]
      filter_upwards [hF_pos] with ε hε
      exact ⟨⟨(hPε ε hε).1.1, hf_le ε hε⟩, trivial⟩
    exact hmem.1.2
  have hP₀_M : P₀ ∈ M := ⟨hP₀_feas, fun P hP => hfP₀_le.trans (hPstar_min hP)⟩
  exact hP₀_notU (hMU hP₀_M)

end OMA.S_mo_327780.Proof

theorem OMA.solution : type_of% @OMA.S_mo_327780.main := by
  intro n _ p hp c hc Q hQ f _ hf
  have hexists : ∀ ε : ℝ, 0 < ε →
      ∃ P ∈ OMA.S_mo_327780.feasibleReg p ε c Q,
        IsMinOn f (OMA.S_mo_327780.feasibleReg p ε c Q) P := by
    intro ε hε
    have hne : (OMA.S_mo_327780.feasibleReg p ε c Q).Nonempty :=
      ⟨Q, OMA.S_mo_327780.Proof.feasible_subset_feasibleReg hε hQ
        (OMA.S_mo_327780.Proof.mem_feasible_self hp hc hQ)⟩
    exact (OMA.S_mo_327780.Proof.isCompact_feasibleReg p ε c hQ).exists_isMinOn hne
      (hf.mono fun P hP => hP.1)
  refine ⟨hexists, ?_, ?_⟩
  · set fstar := sInf (f '' OMA.S_mo_327780.feasible p c Q)
    obtain ⟨Pstar, hPstar_feas, hPstar_min⟩ :=
      (OMA.S_mo_327780.Proof.isCompact_feasible p c hQ).exists_isMinOn
        ⟨Q, OMA.S_mo_327780.Proof.mem_feasible_self hp hc hQ⟩
        (hf.mono fun P hP => hP.1)
    have hfstar_eq : fstar = f Pstar :=
      OMA.S_mo_327780.Proof.sInf_image_eq_of_isMinOn hPstar_feas hPstar_min
    let Pε : ℝ → (Fin n → ℝ) := fun ε =>
      if hε : 0 < ε then Classical.choose (hexists ε hε) else Q
    have hPε : ∀ ε : ℝ, 0 < ε →
        Pε ε ∈ OMA.S_mo_327780.feasibleReg p ε c Q ∧
          IsMinOn f (OMA.S_mo_327780.feasibleReg p ε c Q) (Pε ε) := by
      intro ε hε
      simp only [Pε, dif_pos hε]
      exact Classical.choose_spec (hexists ε hε)
    rw [Metric.tendsto_nhds]
    intro δ hδ
    let C : Set (Fin n → ℝ) :=
      OMA.S_mo_327780.simplex n ∩ f ⁻¹' Set.Iic (fstar - δ / 2)
    have hC_closed : IsClosed C :=
      hf.preimage_isClosed_of_isClosed (OMA.S_mo_327780.Proof.isClosed_simplex n) isClosed_Iic
    have hMU : {P | P ∈ OMA.S_mo_327780.feasible p c Q ∧
        IsMinOn f (OMA.S_mo_327780.feasible p c Q) P} ⊆ Cᶜ := by
      intro P hP hPC
      have hfP : f P = fstar := by
        rw [hfstar_eq]
        exact le_antisymm (hP.2 hPstar_feas) (hPstar_min hP.1)
      have hle : f P ≤ fstar - δ / 2 := hPC.2
      linarith
    have hev := OMA.S_mo_327780.Proof.eventually_mem_open_of_minimizers hp hc hQ hf hPε
      hC_closed.isOpen_compl hMU
    filter_upwards [self_mem_nhdsWithin, hev] with ε hε hnotC
    have hval : sInf (f '' OMA.S_mo_327780.feasibleReg p ε c Q) = f (Pε ε) :=
      OMA.S_mo_327780.Proof.sInf_image_eq_of_isMinOn (hPε ε hε).1 (hPε ε hε).2
    have hle_star : f (Pε ε) ≤ fstar := by
      rw [hfstar_eq]
      exact (hPε ε hε).2 (OMA.S_mo_327780.Proof.feasible_subset_feasibleReg hε hQ hPstar_feas)
    have hgt : fstar - δ / 2 < f (Pε ε) := by
      by_contra hle
      push Not at hle
      exact hnotC ⟨(hPε ε hε).1.1, hle⟩
    rw [hval, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · intro Pε hPε
    set M := {P | P ∈ OMA.S_mo_327780.feasible p c Q ∧
      IsMinOn f (OMA.S_mo_327780.feasible p c Q) P}
    constructor
    · rw [Metric.tendsto_nhds]
      intro δ hδ
      let U : Set (Fin n → ℝ) := {P | Metric.infDist P M < δ}
      have hU_open : IsOpen U := isOpen_lt (Metric.continuous_infDist_pt M) continuous_const
      have hMU : M ⊆ U := by
        intro P hP
        show Metric.infDist P M < δ
        rw [Metric.infDist_zero_of_mem hP]
        exact hδ
      have hev := OMA.S_mo_327780.Proof.eventually_mem_open_of_minimizers hp hc hQ hf hPε
        hU_open hMU
      filter_upwards [hev] with ε hεU
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
      exact hεU
    · intro Pstar hM_eq
      rw [tendsto_nhds]
      intro U hU_open hPstarU
      have hMU : M ⊆ U := by
        rw [hM_eq]
        exact Set.singleton_subset_iff.mpr hPstarU
      exact OMA.S_mo_327780.Proof.eventually_mem_open_of_minimizers hp hc hQ hf hPε
        hU_open hMU
