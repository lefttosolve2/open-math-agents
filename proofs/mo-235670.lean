import OMAStatements.S_mo_235670

namespace OMA.S_mo_235670

section

/-! ### Part 1: General Finite-Dimensional Linear Algebra & Rank-of-Transpose Helpers -/

private lemma finrank_pi_card (K : Type) [Field K] (ι : Type) [Fintype ι] :
    Module.finrank K (ι → K) = Fintype.card ι := by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_self]

private lemma finrank_range_add_finrank_ker {K : Type} [Field K]
    {M N : Type} [AddCommGroup M] [Module K M] [Module.Finite K M]
    [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) :
    Module.finrank K f.range + Module.finrank K f.ker = Module.finrank K M := by
  have h1 := Submodule.finrank_quotient_add_finrank f.ker
  rw [LinearEquiv.finrank_eq f.quotKerEquivRange] at h1
  exact h1

private lemma finrank_eq_zero_iff_subsingleton {K : Type} [Field K]
    {M : Type} [AddCommGroup M] [Module K M] [Module.Finite K M] :
    Module.finrank K M = 0 ↔ ∀ x : M, x = 0 := by
  constructor
  · intro h x
    let b := Module.finBasis K M
    have h0 : (b.equivFun x : Fin (Module.finrank K M) → K) = 0 := by
      funext i; exact Fin.elim0 (h ▸ i)
    exact b.equivFun.injective (h0.trans (map_zero b.equivFun).symm)
  · intro h
    have : Subsingleton M := ⟨fun x y => by rw [h x, h y]⟩
    exact Module.finrank_zero_of_subsingleton

private lemma finrank_bot_eq {K : Type} [Field K]
    {M : Type} [AddCommGroup M] [Module K M] :
    Module.finrank K (⊥ : Submodule K M) = 0 :=
  Module.finrank_zero_of_subsingleton

private lemma finrank_eq_zero_of_eq_bot {K : Type} [Field K]
    {M : Type} [AddCommGroup M] [Module K M] {N : Submodule K M} (h : N = ⊥) :
    Module.finrank K N = 0 := by
  subst h; exact finrank_bot_eq

private lemma finrank_range_zero_eq {K : Type} [Field K]
    {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] :
    Module.finrank K (LinearMap.range (0 : M →ₗ[K] N)) = 0 :=
  finrank_eq_zero_of_eq_bot LinearMap.range_zero

private lemma eq_top_of_finrank_eq {K : Type} [Field K]
    {M : Type} [AddCommGroup M] [Module K M] [Module.Finite K M]
    (N : Submodule K M) (h : Module.finrank K N = Module.finrank K M) : N = ⊤ := by
  have hq := Submodule.finrank_quotient_add_finrank N
  have hq0 : Module.finrank K (M ⧸ N) = 0 := by omega
  have hzero := (finrank_eq_zero_iff_subsingleton (K := K) (M := M ⧸ N)).mp hq0
  rw [eq_top_iff]
  intro x _
  have hx : Submodule.Quotient.mk (p := N) x = 0 := hzero _
  exact (Submodule.Quotient.mk_eq_zero N).mp hx

private lemma finrank_prod_eq {K : Type} [Field K]
    {M N : Type} [AddCommGroup M] [Module K M] [Module.Finite K M]
    [AddCommGroup N] [Module K N] [Module.Finite K N] :
    Module.finrank K (M × N) = Module.finrank K M + Module.finrank K N := by
  let bM := Module.finBasis K M
  let bN := Module.finBasis K N
  let e1 : (M × N) ≃ₗ[K] (Fin (Module.finrank K M) → K) × (Fin (Module.finrank K N) → K) :=
    LinearEquiv.prodCongr bM.equivFun bN.equivFun
  let e2 : ((Fin (Module.finrank K M) → K) × (Fin (Module.finrank K N) → K)) ≃ₗ[K]
      (Fin (Module.finrank K M) ⊕ Fin (Module.finrank K N) → K) :=
    { toFun := fun p => Sum.elim p.1 p.2
      invFun := fun f => (fun i => f (Sum.inl i), fun j => f (Sum.inr j))
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => funext fun s => by cases s <;> rfl
      map_add' := fun _ _ => funext fun s => by cases s <;> rfl
      map_smul' := fun _ _ => funext fun s => by cases s <;> rfl }
  rw [LinearEquiv.finrank_eq (e1.trans e2), finrank_pi_card]
  simp

private lemma finrank_sup_add_finrank_inf {K : Type} [Field K]
    {M : Type} [AddCommGroup M] [Module K M] [Module.Finite K M]
    (A B : Submodule K M) :
    Module.finrank K (A ⊔ B : Submodule K M) + Module.finrank K (A ⊓ B : Submodule K M) =
    Module.finrank K A + Module.finrank K B := by
  let f : (A × B) →ₗ[K] (A ⊔ B : Submodule K M) :=
    { toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
      map_add' := fun p q => Subtype.ext (by simp [add_add_add_comm])
      map_smul' := fun c p => Subtype.ext (by simp [smul_add]) }
  have hsurj : f.range = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rcases Submodule.mem_sup.mp x.2 with ⟨a, ha, b, hb, hab⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩
  have hker : f.ker ≃ₗ[K] (A ⊓ B : Submodule K M) :=
    { toFun := fun p => ⟨p.1.1.1, p.1.1.2, by
        have hp : p.1.1.1 + p.1.2.1 = 0 := congrArg Subtype.val p.2
        have heq : p.1.1.1 = -p.1.2.1 := eq_neg_of_add_eq_zero_left hp
        rw [heq]; exact B.neg_mem p.1.2.2⟩
      invFun := fun x => ⟨(⟨x.1, x.2.1⟩, ⟨-x.1, B.neg_mem x.2.2⟩), Subtype.ext (add_neg_cancel x.1)⟩
      left_inv := fun p => by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · apply Subtype.ext
          have hp : p.1.1.1 + p.1.2.1 = 0 := congrArg Subtype.val p.2
          exact (eq_neg_of_add_eq_zero_right hp).symm
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrk := finrank_range_add_finrank_ker f
  have htop : (⊤ : Submodule K (A ⊔ B : Submodule K M)) ≃ₗ[K] (A ⊔ B : Submodule K M) :=
    Submodule.topEquiv
  rw [hsurj, LinearEquiv.finrank_eq htop, LinearEquiv.finrank_eq hker, finrank_prod_eq] at hrk
  exact hrk

private lemma finrank_homology_add {K : Type} [Field K]
    {M : Type} [AddCommGroup M] [Module K M] [Module.Finite K M]
    {Z B : Submodule K M} (hBZ : B ≤ Z) :
    Module.finrank K (Z ⧸ B.comap Z.subtype) + Module.finrank K B = Module.finrank K Z := by
  have h1 := Submodule.finrank_quotient_add_finrank (B.comap Z.subtype)
  have heq : (B.comap Z.subtype) ≃ₗ[K] B :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, hBZ y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [LinearEquiv.finrank_eq heq] at h1
  exact h1

private lemma finrank_range_transpose_le {K : Type} [Field K]
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : α → β → K) :
    let f : (β → K) →ₗ[K] (α → K) :=
      { toFun := fun x a => ∑ b, A a b * x b
        map_add' := fun _ _ => funext fun _ =>
          (Finset.sum_congr rfl fun _ _ => mul_add _ _ _).trans Finset.sum_add_distrib
        map_smul' := fun _ _ => funext fun _ =>
          (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _).trans (Finset.mul_sum ..).symm }
    let fT : (α → K) →ₗ[K] (β → K) :=
      { toFun := fun y b => ∑ a, A a b * y a
        map_add' := fun _ _ => funext fun _ =>
          (Finset.sum_congr rfl fun _ _ => mul_add _ _ _).trans Finset.sum_add_distrib
        map_smul' := fun _ _ => funext fun _ =>
          (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _).trans (Finset.mul_sum ..).symm }
    Module.finrank K fT.range ≤ Module.finrank K f.range := by
  intro f fT
  let r := Module.finrank K f.range
  let b := Module.finBasis K f.range
  let ψ : (α → K) →ₗ[K] (Fin r → K) :=
    { toFun := fun v i => ∑ a, v a * (b i).1 a
      map_add' := fun _ _ => funext fun _ =>
        (Finset.sum_congr rfl fun _ _ => add_mul _ _ _).trans Finset.sum_add_distrib
      map_smul' := fun _ _ => funext fun _ =>
        (Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _).trans (Finset.mul_sum ..).symm }
  have hker : ψ.ker = fT.ker := by
    ext v
    simp only [LinearMap.mem_ker]
    constructor
    · intro hv
      have horth : ∀ y ∈ f.range, ∑ a, v a * y a = 0 := by
        intro y hy
        let y' : f.range := ⟨y, hy⟩
        have hrepr : y' = ∑ i : Fin r, (b.repr y' i) • b i := (b.sum_repr y').symm
        have hval : ∀ a, y a = ∑ i : Fin r, b.repr y' i * (b i).1 a := by
          intro a
          have := congrArg (fun z : f.range => z.1 a) hrepr
          simpa only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
            smul_eq_mul] using this
        calc ∑ a, v a * y a
            = ∑ a, v a * ∑ i : Fin r, b.repr y' i * (b i).1 a :=
              Finset.sum_congr rfl fun a _ => by rw [hval a]
          _ = ∑ a, ∑ i : Fin r, b.repr y' i * (v a * (b i).1 a) :=
              Finset.sum_congr rfl fun a _ => by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ i : Fin r, b.repr y' i * ∑ a, v a * (b i).1 a := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
          _ = 0 := Finset.sum_eq_zero fun i _ => by
              have hvi : (ψ v) i = 0 := congrFun hv i
              simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk] at hvi
              rw [hvi, mul_zero]
      funext j
      have hj := horth (f (fun k => if k = j then 1 else 0)) ⟨_, rfl⟩
      have hfj : ∀ a, f (fun k => if k = j then 1 else 0) a = A a j := by
        intro a
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have : ∑ a, A a j * v a = ∑ a, v a * f (fun k => if k = j then 1 else 0) a :=
        Finset.sum_congr rfl fun a _ => by rw [hfj a, mul_comm]
      exact this.trans hj
    · intro hv
      funext i
      rcases (b i).2 with ⟨x, hx⟩
      simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
      calc ∑ a, v a * (b i).1 a
          = ∑ a, v a * ∑ j, A a j * x j :=
            Finset.sum_congr rfl fun a _ => by rw [← hx]; rfl
        _ = ∑ a, ∑ j, (A a j * v a) * x j :=
            Finset.sum_congr rfl fun a _ => by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j, (∑ a, A a j * v a) * x j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul ..).symm
        _ = 0 := Finset.sum_eq_zero fun j _ => by
            have hvj : (fT v) j = 0 := congrFun hv j
            simp only [fT, LinearMap.coe_mk, AddHom.coe_mk] at hvj
            rw [hvj, zero_mul]
  have hr1 := finrank_range_add_finrank_ker fT
  have hr2 := finrank_range_add_finrank_ker ψ
  have hle : Module.finrank K ψ.range ≤ r := by
    have := Submodule.finrank_le ψ.range
    rw [finrank_pi_card, Fintype.card_fin] at this
    exact this
  rw [hker] at hr2
  omega

private lemma finrank_range_transpose_eq {K : Type} [Field K]
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : α → β → K) :
    let f : (β → K) →ₗ[K] (α → K) :=
      { toFun := fun x a => ∑ b, A a b * x b
        map_add' := fun _ _ => funext fun _ =>
          (Finset.sum_congr rfl fun _ _ => mul_add _ _ _).trans Finset.sum_add_distrib
        map_smul' := fun _ _ => funext fun _ =>
          (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _).trans (Finset.mul_sum ..).symm }
    let fT : (α → K) →ₗ[K] (β → K) :=
      { toFun := fun y b => ∑ a, A a b * y a
        map_add' := fun _ _ => funext fun _ =>
          (Finset.sum_congr rfl fun _ _ => mul_add _ _ _).trans Finset.sum_add_distrib
        map_smul' := fun _ _ => funext fun _ =>
          (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _).trans (Finset.mul_sum ..).symm }
    Module.finrank K f.range = Module.finrank K fT.range :=
  le_antisymm (finrank_range_transpose_le (fun b a => A a b)) (finrank_range_transpose_le A)

/-! ### Part 2: Free 2-Step Nilpotent Lie Algebra Structure & Universal Property -/

private lemma bracket2_isTwoStepNilpotentLie (K : Type) [Field K] (n : ℕ) :
    IsTwoStepNilpotentLie K (bracket2 K n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z; funext idx; cases idx with
    | inl _ => simp [bracket2]
    | inr p => rcases p with ⟨⟨i, j⟩, _⟩; simp [bracket2]; ring
  · intro x y z; funext idx; cases idx with
    | inl _ => simp [bracket2]
    | inr p => rcases p with ⟨⟨i, j⟩, _⟩; simp [bracket2]; ring
  · intro c x y; funext idx; cases idx with
    | inl _ => simp [bracket2]
    | inr p => rcases p with ⟨⟨i, j⟩, _⟩; simp [bracket2]; ring
  · intro c x y; funext idx; cases idx with
    | inl _ => simp [bracket2]
    | inr p => rcases p with ⟨⟨i, j⟩, _⟩; simp [bracket2]; ring
  · intro x; funext idx; cases idx with
    | inl _ => simp [bracket2]
    | inr p => rcases p with ⟨⟨i, j⟩, _⟩; simp [bracket2]; ring
  · intro x y z; funext idx; cases idx with
    | inl _ => simp [bracket2]
    | inr p => rcases p with ⟨⟨i, j⟩, _⟩; simp [bracket2]

private lemma card_lt_pairs (n : ℕ) :
    Fintype.card { p : Fin n × Fin n // p.1 < p.2 } = n.choose 2 := by
  let e : { p : Fin n × Fin n // p.1 < p.2 } ≃
      { s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard 2 } :=
    { toFun := fun p => ⟨{p.1.1, p.1.2}, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt p.2)⟩⟩
      invFun := fun s => by
        have h2 : s.1.card = 2 := (Finset.mem_powersetCard.mp s.2).2
        have hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
        let a := s.1.min' hne
        let b := s.1.max' hne
        have ha : a ∈ s.1 := Finset.min'_mem s.1 hne
        have hb : b ∈ s.1 := Finset.max'_mem s.1 hne
        have hab : a < b := by
          rcases lt_or_eq_of_le (Finset.min'_le s.1 b hb) with hlt | heq
          · exact hlt
          · exfalso
            have hsub : s.1 ⊆ {a} := by
              intro x hx
              have h1 : a ≤ x := Finset.min'_le s.1 x hx
              have h2' : x ≤ b := Finset.le_max' s.1 x hx
              have : x = a := le_antisymm (by change x ≤ s.1.min' hne; rw [heq]; exact h2') h1
              simp [this]
            have := Finset.card_le_card hsub
            simp at this; omega
        exact ⟨(a, b), hab⟩
      left_inv := fun ⟨⟨i, j⟩, hij⟩ => by
        apply Subtype.ext; apply Prod.ext
        · dsimp only
          apply le_antisymm
          · exact Finset.min'_le _ i (by simp)
          · apply Finset.le_min'
            intro x hx; simp at hx; rcases hx with rfl | rfl
            · exact le_rfl
            · exact le_of_lt hij
        · dsimp only
          apply le_antisymm
          · apply Finset.max'_le
            intro x hx; simp at hx; rcases hx with rfl | rfl
            · exact le_of_lt hij
            · exact le_rfl
          · exact Finset.le_max' _ j (by simp)
      right_inv := fun ⟨s, hs⟩ => by
        apply Subtype.ext
        have h2 : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
        have hne : s.Nonempty := Finset.card_pos.mp (by omega)
        dsimp only
        have ha : s.min' hne ∈ s := Finset.min'_mem s hne
        have hb : s.max' hne ∈ s := Finset.max'_mem s hne
        have hsub : ({s.min' hne, s.max' hne} : Finset (Fin n)) ⊆ s := by
          intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        have hne_ab : s.min' hne ≠ s.max' hne := by
          intro heq
          have hsub1 : s ⊆ {s.min' hne} := by
            intro x hx
            have h1 := Finset.min'_le s x hx
            have h2' := Finset.le_max' s x hx
            simp [le_antisymm (heq ▸ h2') h1]
          have := Finset.card_le_card hsub1
          simp at this; omega
        exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne_ab, h2]) }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

private lemma card_freeNilp2Idx (n : ℕ) :
    Fintype.card (FreeNilp2Idx n) = n + n.choose 2 := by
  rw [Fintype.card_sum, Fintype.card_fin, card_lt_pairs]

private lemma finrank_freeNilp2 (K : Type) [Field K] (n : ℕ) :
    Module.finrank K (FreeNilp2 K n) = n + n.choose 2 := by
  rw [finrank_pi_card, card_freeNilp2Idx]

private lemma br_skew {K : Type} [Field K] {L : Type} [AddCommGroup L] [Module K L]
    {br : L → L → L} (hbr : IsTwoStepNilpotentLie K br) (u v : L) :
    br v u = -br u v := by
  have h0 : br (u + v) (u + v) = 0 := hbr.2.2.2.2.1 (u + v)
  rw [hbr.1, hbr.2.1, hbr.2.1, hbr.2.2.2.2.1 u, hbr.2.2.2.2.1 v, zero_add, add_zero] at h0
  exact eq_neg_of_add_eq_zero_right h0

private lemma br_zero_left {K : Type} [Field K] {L : Type} [AddCommGroup L] [Module K L]
    {br : L → L → L} (hbr : IsTwoStepNilpotentLie K br) (v : L) : br 0 v = 0 := by
  have := hbr.2.2.1 0 0 v
  simpa using this

private lemma br_zero_right {K : Type} [Field K] {L : Type} [AddCommGroup L] [Module K L]
    {br : L → L → L} (hbr : IsTwoStepNilpotentLie K br) (u : L) : br u 0 = 0 := by
  have := hbr.2.2.2.1 0 u 0
  simpa using this

private lemma br_sum_left {K : Type} [Field K] {L : Type} [AddCommGroup L] [Module K L]
    {br : L → L → L} (hbr : IsTwoStepNilpotentLie K br) {ι : Type*} (s : Finset ι)
    (g : ι → L) (v : L) : br (∑ i ∈ s, g i) v = ∑ i ∈ s, br (g i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [br_zero_left hbr]
  | insert a s ha ih => rw [Finset.sum_insert ha, hbr.1, ih, Finset.sum_insert ha]

private lemma br_sum_right {K : Type} [Field K] {L : Type} [AddCommGroup L] [Module K L]
    {br : L → L → L} (hbr : IsTwoStepNilpotentLie K br) {ι : Type*} (s : Finset ι)
    (u : L) (g : ι → L) : br u (∑ i ∈ s, g i) = ∑ i ∈ s, br u (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [br_zero_right hbr]
  | insert a s ha ih => rw [Finset.sum_insert ha, hbr.2.1, ih, Finset.sum_insert ha]

private lemma freeNilp2_universal (K : Type) [Field K] (n : ℕ)
    (L : Type) [AddCommGroup L] [Module K L] (br : L → L → L)
    (hbr : IsTwoStepNilpotentLie K br) (f : Fin n → L) :
    ∃! (Φ : FreeNilp2 K n →ₗ[K] L),
      (∀ x y, Φ (bracket2 K n x y) = br (Φ x) (Φ y)) ∧
      (∀ i : Fin n, Φ (freeNilp2Gen K n i) = f i) := by
  let Φ : FreeNilp2 K n →ₗ[K] L :=
    { toFun := fun x =>
        (∑ i : Fin n, x (Sum.inl i) • f i) +
        ∑ z : { p : Fin n × Fin n // p.1 < p.2 }, x (Sum.inr z) • br (f z.1.1) (f z.1.2)
      map_add' := fun x y => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add,
          Finset.smul_sum] }
  refine ⟨Φ, ⟨?_, ?_⟩, ?_⟩
  · intro x y
    have hbr_inr_r : ∀ (u : L) (z : { p : Fin n × Fin n // p.1 < p.2 }),
        br u (br (f z.1.1) (f z.1.2)) = 0 := fun u z => hbr.2.2.2.2.2 u (f z.1.1) (f z.1.2)
    have hbr_inr_l : ∀ (z : { p : Fin n × Fin n // p.1 < p.2 }) (v : L),
        br (br (f z.1.1) (f z.1.2)) v = 0 := fun z v => by
      rw [br_skew hbr, hbr_inr_r, neg_zero]
    have hrhs : br (Φ x) (Φ y) =
        ∑ i : Fin n, ∑ j : Fin n, (x (Sum.inl i) * y (Sum.inl j)) • br (f i) (f j) := by
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hbr.1, hbr.2.1, hbr.2.1]
      have h01 : br (∑ i : Fin n, x (Sum.inl i) • f i)
          (∑ z : { p : Fin n × Fin n // p.1 < p.2 }, y (Sum.inr z) • br (f z.1.1) (f z.1.2)) = 0 := by
        rw [br_sum_right hbr]
        exact Finset.sum_eq_zero fun z _ => by rw [hbr.2.2.2.1, hbr_inr_r, smul_zero]
      have h02 : br (∑ z : { p : Fin n × Fin n // p.1 < p.2 }, x (Sum.inr z) • br (f z.1.1) (f z.1.2))
          (∑ i : Fin n, y (Sum.inl i) • f i) = 0 := by
        rw [br_sum_left hbr]
        exact Finset.sum_eq_zero fun z _ => by rw [hbr.2.2.1, hbr_inr_l, smul_zero]
      have h03 : br (∑ z : { p : Fin n × Fin n // p.1 < p.2 }, x (Sum.inr z) • br (f z.1.1) (f z.1.2))
          (∑ z : { p : Fin n × Fin n // p.1 < p.2 }, y (Sum.inr z) • br (f z.1.1) (f z.1.2)) = 0 := by
        rw [br_sum_left hbr]
        exact Finset.sum_eq_zero fun z _ => by rw [hbr.2.2.1, hbr_inr_l, smul_zero]
      rw [h01, h02, h03, add_zero, add_zero, add_zero]
      rw [br_sum_left hbr]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [br_sum_right hbr]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hbr.2.2.1, hbr.2.2.2.1, mul_smul]
    rw [hrhs]
    have hlhs : Φ (bracket2 K n x y) =
        ∑ z : { p : Fin n × Fin n // p.1 < p.2 },
          (x (Sum.inl z.1.1) * y (Sum.inl z.1.2) - x (Sum.inl z.1.2) * y (Sum.inl z.1.1)) •
            br (f z.1.1) (f z.1.2) := by
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, bracket2, zero_smul, Finset.sum_const_zero,
        zero_add]
    rw [hlhs]
    -- Split double sum into i < j, i = j, and j < i
    have hsplit : (∑ i : Fin n, ∑ j : Fin n, (x (Sum.inl i) * y (Sum.inl j)) • br (f i) (f j)) =
        (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
          (x (Sum.inl p.1) * y (Sum.inl p.2)) • br (f p.1) (f p.2)) +
        (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1),
          (x (Sum.inl p.1) * y (Sum.inl p.2)) • br (f p.1) (f p.2)) := by
      rw [← Fintype.sum_prod_type']
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n × Fin n)) (fun p => p.1 < p.2)]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun p : Fin n × Fin n => p.2 < p.1)]
      have hdiag : ∑ p ∈ ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => ¬p.1 < p.2)).filter
          (fun p => ¬p.2 < p.1), (x (Sum.inl p.1) * y (Sum.inl p.2)) • br (f p.1) (f p.2) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have heq : p.1 = p.2 := le_antisymm (not_lt.mp hp.2) (not_lt.mp hp.1)
        rw [heq, hbr.2.2.2.2.1, smul_zero]
      rw [hdiag, add_zero]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨not_lt.mpr (le_of_lt h), h⟩⟩
    rw [hsplit]
    have hswap : (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1),
        (x (Sum.inl p.1) * y (Sum.inl p.2)) • br (f p.1) (f p.2)) =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
        (-(x (Sum.inl p.2) * y (Sum.inl p.1))) • br (f p.1) (f p.2) := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq; exact ⟨(q.2, q.1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq, rfl⟩
      · intro p _
        dsimp only
        rw [br_skew hbr (f p.2) (f p.1), smul_neg, neg_smul]
    rw [hswap, ← Finset.sum_add_distrib]
    symm
    refine Finset.sum_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro z _; exact ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩, rfl⟩
    · intro p _; simp only [sub_eq_add_neg, add_smul]
  · intro i
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, freeNilp2Gen]
    have h1 : (∑ j : Fin n, (if (Sum.inl j : FreeNilp2Idx n) = Sum.inl i then (1 : K) else 0) • f j) = f i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h2 : (∑ z : { p : Fin n × Fin n // p.1 < p.2 },
        (if (Sum.inr z : FreeNilp2Idx n) = Sum.inl i then (1 : K) else 0) • br (f z.1.1) (f z.1.2)) = 0 :=
      Finset.sum_eq_zero fun _ _ => by simp
    rw [h1, h2, add_zero]
  · intro Ψ ⟨hΨbr, hΨgen⟩
    apply LinearMap.ext
    intro x
    have hx_decomp : x = (∑ i : Fin n, x (Sum.inl i) • freeNilp2Gen K n i) +
        ∑ z : { p : Fin n × Fin n // p.1 < p.2 },
          x (Sum.inr z) • bracket2 K n (freeNilp2Gen K n z.1.1) (freeNilp2Gen K n z.1.2) := by
      funext idx
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      cases idx with
      | inl i =>
        have h1 : (∑ j : Fin n, x (Sum.inl j) * freeNilp2Gen K n j (Sum.inl i)) = x (Sum.inl i) := by
          rw [Finset.sum_eq_single i]
          · simp [freeNilp2Gen]
          · intro j _ hji; simp [freeNilp2Gen, Ne.symm hji]
          · intro h; exact absurd (Finset.mem_univ i) h
        have h2 : (∑ z : { p : Fin n × Fin n // p.1 < p.2 },
            x (Sum.inr z) * bracket2 K n (freeNilp2Gen K n z.1.1) (freeNilp2Gen K n z.1.2) (Sum.inl i)) = 0 :=
          Finset.sum_eq_zero fun _ _ => by simp [bracket2]
        rw [h1, h2, add_zero]
      | inr z =>
        have h1 : (∑ j : Fin n, x (Sum.inl j) * freeNilp2Gen K n j (Sum.inr z)) = 0 :=
          Finset.sum_eq_zero fun _ _ => by simp [freeNilp2Gen]
        have h2 : (∑ w : { p : Fin n × Fin n // p.1 < p.2 },
            x (Sum.inr w) * bracket2 K n (freeNilp2Gen K n w.1.1) (freeNilp2Gen K n w.1.2) (Sum.inr z)) =
            x (Sum.inr z) := by
          rw [Finset.sum_eq_single z]
          · rcases z with ⟨⟨i, j⟩, hij⟩
            simp [bracket2, freeNilp2Gen, ne_of_lt hij, ne_of_gt hij]
          · intro w _ hwz
            rcases w with ⟨⟨a, b⟩, hab⟩; rcases z with ⟨⟨i, j⟩, hij⟩
            dsimp only at hab hij
            have hne : a ≠ i ∨ b ≠ j := by
              by_contra h; push Not at h
              exact hwz (Subtype.ext (Prod.ext h.1 h.2))
            have hbr0 : bracket2 K n (freeNilp2Gen K n a) (freeNilp2Gen K n b)
                (Sum.inr ⟨(i, j), hij⟩) = 0 := by
              simp only [bracket2, freeNilp2Gen, Sum.inl.injEq]
              by_cases hai : i = a <;> by_cases hbj : j = b
              · exfalso; rcases hne with h | h <;> [exact h hai.symm; exact h hbj.symm]
              · simp [hai, hbj, show ¬ j = a by intro h; omega]
              · simp [hai, hbj, show ¬ i = b by intro h; omega]
              · simp only [hai, hbj, ↓reduceIte, zero_mul, zero_sub, neg_eq_zero]
                by_cases hbi : i = b <;> by_cases haj : j = a
                · omega
                · simp [hbi, haj]
                · simp [hbi, haj]
                · simp [hbi, haj]
            rw [hbr0, mul_zero]
          · intro h; exact absurd (Finset.mem_univ z) h
        rw [h1, h2, zero_add]
    conv_lhs => rw [hx_decomp]
    simp only [map_add, map_sum, map_smul, hΨbr, hΨgen]
    rfl

/-! ### Part 3: Chevalley-Eilenberg Complex, Duality, Poincare Duality & Euler Characteristic -/

private lemma idxRank_injective (n : ℕ) : Function.Injective (idxRank n) := by
  intro x y h
  cases x with
  | inl i =>
    cases y with
    | inl j => exact congrArg Sum.inl (Fin.ext h)
    | inr q =>
      simp only [idxRank] at h
      omega
  | inr p =>
    cases y with
    | inl j =>
      simp only [idxRank] at h
      omega
    | inr q =>
      rcases p with ⟨⟨i₁, j₁⟩, hp⟩; rcases q with ⟨⟨i₂, j₂⟩, hq⟩
      simp only [idxRank] at h
      have hi : i₁.1 = i₂.1 := by
        have h1 : i₁.1 * n + j₁.1 = i₂.1 * n + j₂.1 := by omega
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (i₁.1 + 1) * n ≤ i₂.1 * n := Nat.mul_le_mul_right n hlt
          nlinarith [j₁.2, j₂.2]
        · have : (i₂.1 + 1) * n ≤ i₁.1 * n := Nat.mul_le_mul_right n hgt
          nlinarith [j₁.2, j₂.2]
      have hj : j₁.1 = j₂.1 := by
        rw [hi] at h; omega
      exact congrArg Sum.inr (Subtype.ext (Prod.ext (Fin.ext hi) (Fin.ext hj)))

private lemma idxRank_inl_lt_inr (n : ℕ) (i : Fin n) (z : { p : Fin n × Fin n // p.1 < p.2 }) :
    idxRank n (Sum.inl i) < idxRank n (Sum.inr z) := by
  simp only [idxRank]; omega

private lemma neg_one_pow_add_mod2 (a b : ℕ) (h : (a + b) % 2 = 1) :
    (-1 : ℤ) ^ a + (-1 : ℤ) ^ b = 0 := by
  have ha : (-1 : ℤ) ^ a = if a % 2 = 0 then 1 else -1 := by
    rw [← Nat.div_add_mod a 2, pow_add, pow_mul]
    norm_num
    rcases Nat.mod_two_eq_zero_or_one a with hm | hm <;> simp [hm]
  have hb : (-1 : ℤ) ^ b = if b % 2 = 0 then 1 else -1 := by
    rw [← Nat.div_add_mod b 2, pow_add, pow_mul]
    norm_num
    rcases Nat.mod_two_eq_zero_or_one b with hm | hm <;> simp [hm]
  rw [ha, hb]
  rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;> simp [h1, h2] <;> omega

private lemma neg_one_pow_eq_of_mod2 (a b : ℕ) (h : a % 2 = b % 2) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  have ha : (-1 : ℤ) ^ a = if a % 2 = 0 then 1 else -1 := by
    rw [← Nat.div_add_mod a 2, pow_add, pow_mul]
    norm_num
    rcases Nat.mod_two_eq_zero_or_one a with hm | hm <;> simp [hm]
  have hb : (-1 : ℤ) ^ b = if b % 2 = 0 then 1 else -1 := by
    rw [← Nat.div_add_mod b 2, pow_add, pow_mul]
    norm_num
    rcases Nat.mod_two_eq_zero_or_one b with hm | hm <;> simp [hm]
  rw [ha, hb, h]

private lemma elemPos_erase (n : ℕ) (s : Finset (FreeNilp2Idx n)) (a x : FreeNilp2Idx n)
    (ha : a ∈ s) :
    elemPos n (s.erase a) x =
    elemPos n s x - if idxRank n a < idxRank n x then 1 else 0 := by
  simp only [elemPos]
  have hfe : (s.erase a).filter (fun y => idxRank n y < idxRank n x) =
      (s.filter (fun y => idxRank n y < idxRank n x)).erase a := by
    ext y; simp [and_comm, and_left_comm]
  rw [hfe]
  by_cases hax : idxRank n a < idxRank n x
  · rw [if_pos hax, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ha, hax⟩)]
  · rw [if_neg hax, Nat.sub_zero, Finset.erase_eq_of_notMem]
    simp [hax]

private lemma elemPos_insert (n : ℕ) (s : Finset (FreeNilp2Idx n)) (a x : FreeNilp2Idx n)
    (ha : a ∉ s) :
    elemPos n (insert a s) x =
    elemPos n s x + if idxRank n a < idxRank n x then 1 else 0 := by
  simp only [elemPos]
  by_cases hax : idxRank n a < idxRank n x
  · rw [if_pos hax, Finset.filter_insert, if_pos hax, Finset.card_insert_of_notMem]
    simp [ha]
  · rw [if_neg hax, Nat.add_zero, Finset.filter_insert, if_neg hax]

private lemma ceMatrixEntry_eq_single (n p : ℕ) (S : CEBasis n p) (T : CEBasis n (p + 1))
    (z : { q : Fin n × Fin n // q.1 < q.2 })
    (h1 : Sum.inl z.1.1 ∈ T.1) (h2 : Sum.inl z.1.2 ∈ T.1) (h3 : Sum.inr z ∉ T.1)
    (hS : S.1 = insert (Sum.inr z) ((T.1.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2))) :
    ceMatrixEntry n p S T =
      (-1 : ℤ) ^ (elemPos n T.1 (Sum.inl z.1.1) + elemPos n T.1 (Sum.inl z.1.2) +
        elemPos n ((T.1.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2)) (Sum.inr z)) := by
  simp only [ceMatrixEntry]
  rw [Finset.sum_eq_single z]
  · simp [h1, h2, h3, hS]
  · intro w _ hwz
    rw [if_neg]
    intro ⟨_, _, hw3, hwS⟩
    have hmem : Sum.inr w ∈ S.1 := by rw [hwS]; exact Finset.mem_insert_self _ _
    rw [hS] at hmem
    rcases Finset.mem_insert.mp hmem with h | h
    · exact hwz (Sum.inr.inj h)
    · exact hw3 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  · intro h; exact absurd (Finset.mem_univ z) h

private lemma ceMatrixEntry_ne_zero_iff (n p : ℕ) (S : CEBasis n p) (T : CEBasis n (p + 1)) :
    ceMatrixEntry n p S T ≠ 0 ↔
    ∃ z : { q : Fin n × Fin n // q.1 < q.2 },
      Sum.inl z.1.1 ∈ T.1 ∧ Sum.inl z.1.2 ∈ T.1 ∧ Sum.inr z ∉ T.1 ∧
      S.1 = insert (Sum.inr z) ((T.1.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2)) := by
  constructor
  · intro hne
    by_contra h
    push Not at h
    apply hne
    simp only [ceMatrixEntry]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [if_neg]
    intro ⟨h1, h2, h3, h4⟩
    exact h z h1 h2 h3 h4
  · rintro ⟨z, h1, h2, h3, h4⟩
    rw [ceMatrixEntry_eq_single n p S T z h1 h2 h3 h4]
    exact pow_ne_zero _ (by norm_num)

private lemma ceMatrixEntry_comp_eq_zero (n p : ℕ) (U : CEBasis n p) (T : CEBasis n (p + 2)) :
    ∑ S : CEBasis n (p + 1), ceMatrixEntry n p U S * ceMatrixEntry n (p + 1) S T = 0 := by
  -- Helper: if S gives a nonzero product, extract its unique step pair (z1, z2)
  let nz := (Finset.univ : Finset (CEBasis n (p + 1))).filter
    (fun S => ceMatrixEntry n p U S * ceMatrixEntry n (p + 1) S T ≠ 0)
  rw [← Finset.sum_filter_of_ne (p := fun S => ceMatrixEntry n p U S * ceMatrixEntry n (p + 1) S T ≠ 0)
    (fun _ _ h => h)]
  -- Show every S in nz has a unique partner S' in nz obtained by swapping the two steps
  have hstep : ∀ S ∈ nz, ∃ z₁ z₂ : { q : Fin n × Fin n // q.1 < q.2 },
      z₁ ≠ z₂ ∧
      Sum.inl z₁.1.1 ∈ T.1 ∧ Sum.inl z₁.1.2 ∈ T.1 ∧ Sum.inr z₁ ∉ T.1 ∧
      Sum.inl z₂.1.1 ∈ T.1 ∧ Sum.inl z₂.1.2 ∈ T.1 ∧ Sum.inr z₂ ∉ T.1 ∧
      z₁.1.1 ≠ z₂.1.1 ∧ z₁.1.1 ≠ z₂.1.2 ∧ z₁.1.2 ≠ z₂.1.1 ∧ z₁.1.2 ≠ z₂.1.2 ∧
      S.1 = insert (Sum.inr z₁) ((T.1.erase (Sum.inl z₁.1.1)).erase (Sum.inl z₁.1.2)) ∧
      U.1 = insert (Sum.inr z₂) ((S.1.erase (Sum.inl z₂.1.1)).erase (Sum.inl z₂.1.2)) := by
    intro S hS
    have hmul : ceMatrixEntry n p U S * ceMatrixEntry n (p + 1) S T ≠ 0 :=
      (Finset.mem_filter.mp hS).2
    have h1 := (ceMatrixEntry_ne_zero_iff n (p + 1) S T).mp (right_ne_zero_of_mul hmul)
    have h2 := (ceMatrixEntry_ne_zero_iff n p U S).mp (left_ne_zero_of_mul hmul)
    rcases h1 with ⟨z₁, h1a, h1b, h1c, h1S⟩
    rcases h2 with ⟨z₂, h2a, h2b, h2c, h2U⟩
    have hz12 : z₁ ≠ z₂ := by
      intro heq; subst heq; apply h2c; rw [h1S]; exact Finset.mem_insert_self _ _
    have h2aT : Sum.inl z₂.1.1 ∈ T.1 := by
      rw [h1S] at h2a
      rcases Finset.mem_insert.mp h2a with h | h
      · exact absurd h (by simp)
      · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
    have h2bT : Sum.inl z₂.1.2 ∈ T.1 := by
      rw [h1S] at h2b
      rcases Finset.mem_insert.mp h2b with h | h
      · exact absurd h (by simp)
      · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
    have h2cT : Sum.inr z₂ ∉ T.1 := by
      intro hm; apply h2c; rw [h1S]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp, Finset.mem_erase.mpr ⟨by simp, hm⟩⟩)
    have hd1 : z₁.1.1 ≠ z₂.1.1 := by
      intro heq; rw [h1S] at h2a
      rcases Finset.mem_insert.mp h2a with h | h
      · exact absurd h (by simp)
      · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 (congrArg Sum.inl heq.symm)
    have hd2 : z₁.1.1 ≠ z₂.1.2 := by
      intro heq; rw [h1S] at h2b
      rcases Finset.mem_insert.mp h2b with h | h
      · exact absurd h (by simp)
      · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 (congrArg Sum.inl heq.symm)
    have hd3 : z₁.1.2 ≠ z₂.1.1 := by
      intro heq; rw [h1S] at h2a
      rcases Finset.mem_insert.mp h2a with h | h
      · exact absurd h (by simp)
      · exact (Finset.mem_erase.mp h).1 (congrArg Sum.inl heq.symm)
    have hd4 : z₁.1.2 ≠ z₂.1.2 := by
      intro heq; rw [h1S] at h2b
      rcases Finset.mem_insert.mp h2b with h | h
      · exact absurd h (by simp)
      · exact (Finset.mem_erase.mp h).1 (congrArg Sum.inl heq.symm)
    exact ⟨z₁, z₂, hz12, h1a, h1b, h1c, h2aT, h2bT, h2cT, hd1, hd2, hd3, hd4, h1S, h2U⟩
  by_cases hne : nz.Nonempty
  · rcases hne with ⟨S₁, hS₁⟩
    rcases hstep S₁ hS₁ with ⟨z₁, z₂, hz12, h1a, h1b, h1c, h2a, h2b, h2c, hd1, hd2, hd3, hd4, hS1_eq, hU_eq⟩
    have hcardT : T.1.card = p + 2 := (Finset.mem_powersetCard.mp T.2).2
    let s₂_set := insert (Sum.inr z₂) ((T.1.erase (Sum.inl z₂.1.1)).erase (Sum.inl z₂.1.2))
    have hs2_card : s₂_set.card = p + 1 := by
      have hne2 : (Sum.inl z₂.1.1 : FreeNilp2Idx n) ≠ Sum.inl z₂.1.2 :=
        fun h => ne_of_lt z₂.2 (Sum.inl.inj h)
      have hm1 : Sum.inl z₂.1.2 ∈ T.1.erase (Sum.inl z₂.1.1) :=
        Finset.mem_erase.mpr ⟨hne2.symm, h2b⟩
      have hn2 : Sum.inr z₂ ∉ (T.1.erase (Sum.inl z₂.1.1)).erase (Sum.inl z₂.1.2) :=
        fun h => h2c (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      rw [Finset.card_insert_of_notMem hn2, Finset.card_erase_of_mem hm1,
        Finset.card_erase_of_mem h2a, hcardT]
      omega
    let S₂ : CEBasis n (p + 1) :=
      ⟨s₂_set, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs2_card⟩⟩
    have hS1_ne_S2 : S₁ ≠ S₂ := by
      intro heq
      have hm : Sum.inr z₁ ∈ S₂.1 := by rw [← heq, hS1_eq]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hm with h | h
      · exact hz12 (Sum.inr.inj h)
      · exact h1c (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    have hU_eq2 : U.1 = insert (Sum.inr z₁) ((S₂.1.erase (Sum.inl z₁.1.1)).erase (Sum.inl z₁.1.2)) := by
      rw [hU_eq, hS1_eq]
      ext x
      simp only [s₂_set, S₂, Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro hx
        rcases hx with rfl | ⟨hx2b, hx2a, hx1 | ⟨hx1b, hx1a, hxT⟩⟩
        · exact Or.inr ⟨by simp, by simp, Or.inl rfl⟩
        · exact Or.inl hx1
        · exact Or.inr ⟨hx1b, hx1a, Or.inr ⟨hx2b, hx2a, hxT⟩⟩
      · intro hx
        rcases hx with rfl | ⟨hx1b, hx1a, hx2 | ⟨hx2b, hx2a, hxT⟩⟩
        · exact Or.inr ⟨by simp, by simp, Or.inl rfl⟩
        · exact Or.inl hx2
        · exact Or.inr ⟨hx2b, hx2a, Or.inr ⟨hx1b, hx1a, hxT⟩⟩
    -- Prove nz = {S₁, S₂}
    have hnz_eq : nz = {S₁, S₂} := by
      ext S
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hS
        rcases hstep S hS with ⟨w₁, w₂, hw12, _, _, hw1c, _, _, hw2c, _, _, _, _, hSw, hUw⟩
        have hw1U : Sum.inr w₁ ∈ U.1 := by
          rw [hUw]
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp,
            Finset.mem_erase.mpr ⟨by simp, by rw [hSw]; exact Finset.mem_insert_self _ _⟩⟩)
        rw [hU_eq, hS1_eq] at hw1U
        rcases Finset.mem_insert.mp hw1U with h | h
        · have heq : w₁ = z₂ := Sum.inr.inj h
          right; apply Subtype.ext; rw [hSw, heq]
        · rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)) with h' | h'
          · have heq : w₁ = z₁ := Sum.inr.inj h'
            left; apply Subtype.ext; rw [hSw, heq, hS1_eq]
          · exact absurd (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h')) hw1c
      · intro hS
        rcases hS with rfl | rfl
        · exact hS₁
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_ne_zero ?_ ?_⟩
          · exact (ceMatrixEntry_ne_zero_iff n p U S₂).mpr ⟨z₁,
              Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hd2 (Sum.inl.inj h),
                Finset.mem_erase.mpr ⟨fun h => hd1 (Sum.inl.inj h), h1a⟩⟩),
              Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hd4 (Sum.inl.inj h),
                Finset.mem_erase.mpr ⟨fun h => hd3 (Sum.inl.inj h), h1b⟩⟩),
              fun h => by
                rcases Finset.mem_insert.mp h with h' | h'
                · exact hz12 (Sum.inr.inj h')
                · exact h1c (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h')),
              hU_eq2⟩
          · exact (ceMatrixEntry_ne_zero_iff n (p + 1) S₂ T).mpr ⟨z₂, h2a, h2b, h2c, rfl⟩
    change ∑ x ∈ nz, ceMatrixEntry n p U x * ceMatrixEntry n (p + 1) x T = 0
    rw [hnz_eq, Finset.sum_pair hS1_ne_S2]
    -- Compute the exact exponents for path 1 (S₁) and path 2 (S₂)
    have hS1_2a : Sum.inl z₂.1.1 ∈ S₁.1 := by
      rw [hS1_eq]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨fun h => hd3 (Sum.inl.inj h).symm, Finset.mem_erase.mpr ⟨fun h => hd1 (Sum.inl.inj h).symm, h2a⟩⟩)
    have hS1_2b : Sum.inl z₂.1.2 ∈ S₁.1 := by
      rw [hS1_eq]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨fun h => hd4 (Sum.inl.inj h).symm, Finset.mem_erase.mpr ⟨fun h => hd2 (Sum.inl.inj h).symm, h2b⟩⟩)
    have hS1_2c : Sum.inr z₂ ∉ S₁.1 := by
      rw [hS1_eq]; intro h; rcases Finset.mem_insert.mp h with h' | h'
      · exact hz12 (Sum.inr.inj h').symm
      · exact h2c (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h'))
    have hS2_1a : Sum.inl z₁.1.1 ∈ S₂.1 :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨fun h => hd2 (Sum.inl.inj h), Finset.mem_erase.mpr ⟨fun h => hd1 (Sum.inl.inj h), h1a⟩⟩)
    have hS2_1b : Sum.inl z₁.1.2 ∈ S₂.1 :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨fun h => hd4 (Sum.inl.inj h), Finset.mem_erase.mpr ⟨fun h => hd3 (Sum.inl.inj h), h1b⟩⟩)
    have hS2_1c : Sum.inr z₁ ∉ S₂.1 := by
      intro h; rcases Finset.mem_insert.mp h with h' | h'
      · exact hz12 (Sum.inr.inj h')
      · exact h1c (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h'))
    rw [ceMatrixEntry_eq_single n p U S₁ z₂ hS1_2a hS1_2b hS1_2c hU_eq,
        ceMatrixEntry_eq_single n (p + 1) S₁ T z₁ h1a h1b h1c hS1_eq,
        ceMatrixEntry_eq_single n p U S₂ z₁ hS2_1a hS2_1b hS2_1c hU_eq2,
        ceMatrixEntry_eq_single n (p + 1) S₂ T z₂ h2a h2b h2c rfl,
        ← pow_add, ← pow_add]
    apply neg_one_pow_add_mod2
    -- Compare the two exponents mod 2 using elemPos_insert / elemPos_erase
    have hne1 : (Sum.inl z₁.1.1 : FreeNilp2Idx n) ≠ Sum.inl z₁.1.2 :=
      fun h => ne_of_lt z₁.2 (Sum.inl.inj h)
    have hne2 : (Sum.inl z₂.1.1 : FreeNilp2Idx n) ≠ Sum.inl z₂.1.2 :=
      fun h => ne_of_lt z₂.2 (Sum.inl.inj h)
    have h1b' : Sum.inl z₁.1.2 ∈ T.1.erase (Sum.inl z₁.1.1) := Finset.mem_erase.mpr ⟨hne1.symm, h1b⟩
    have h2b' : Sum.inl z₂.1.2 ∈ T.1.erase (Sum.inl z₂.1.1) := Finset.mem_erase.mpr ⟨hne2.symm, h2b⟩
    have h1c' : Sum.inr z₁ ∉ (T.1.erase (Sum.inl z₁.1.1)).erase (Sum.inl z₁.1.2) :=
      fun h => h1c (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    have h2c' : Sum.inr z₂ ∉ (T.1.erase (Sum.inl z₂.1.1)).erase (Sum.inl z₂.1.2) :=
      fun h => h2c (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    -- Express elemPos in S₁ and S₂ in terms of T
    have hp_S1_2a : elemPos n S₁.1 (Sum.inl z₂.1.1) =
        elemPos n T.1 (Sum.inl z₂.1.1) -
          (if idxRank n (Sum.inl z₁.1.1) < idxRank n (Sum.inl z₂.1.1) then 1 else 0) -
          (if idxRank n (Sum.inl z₁.1.2) < idxRank n (Sum.inl z₂.1.1) then 1 else 0) := by
      rw [hS1_eq, elemPos_insert n _ _ _ h1c',
        if_neg (not_lt.mpr (le_of_lt (idxRank_inl_lt_inr n z₂.1.1 z₁))), Nat.add_zero,
        elemPos_erase n _ _ _ h1b', elemPos_erase n _ _ _ h1a]
    have hp_S1_2b : elemPos n S₁.1 (Sum.inl z₂.1.2) =
        elemPos n T.1 (Sum.inl z₂.1.2) -
          (if idxRank n (Sum.inl z₁.1.1) < idxRank n (Sum.inl z₂.1.2) then 1 else 0) -
          (if idxRank n (Sum.inl z₁.1.2) < idxRank n (Sum.inl z₂.1.2) then 1 else 0) := by
      rw [hS1_eq, elemPos_insert n _ _ _ h1c',
        if_neg (not_lt.mpr (le_of_lt (idxRank_inl_lt_inr n z₂.1.2 z₁))), Nat.add_zero,
        elemPos_erase n _ _ _ h1b', elemPos_erase n _ _ _ h1a]
    have hp_S2_1a : elemPos n S₂.1 (Sum.inl z₁.1.1) =
        elemPos n T.1 (Sum.inl z₁.1.1) -
          (if idxRank n (Sum.inl z₂.1.1) < idxRank n (Sum.inl z₁.1.1) then 1 else 0) -
          (if idxRank n (Sum.inl z₂.1.2) < idxRank n (Sum.inl z₁.1.1) then 1 else 0) := by
      change elemPos n s₂_set (Sum.inl z₁.1.1) = _
      rw [elemPos_insert n _ _ _ h2c',
        if_neg (not_lt.mpr (le_of_lt (idxRank_inl_lt_inr n z₁.1.1 z₂))), Nat.add_zero,
        elemPos_erase n _ _ _ h2b', elemPos_erase n _ _ _ h2a]
    have hp_S2_1b : elemPos n S₂.1 (Sum.inl z₁.1.2) =
        elemPos n T.1 (Sum.inl z₁.1.2) -
          (if idxRank n (Sum.inl z₂.1.1) < idxRank n (Sum.inl z₁.1.2) then 1 else 0) -
          (if idxRank n (Sum.inl z₂.1.2) < idxRank n (Sum.inl z₁.1.2) then 1 else 0) := by
      change elemPos n s₂_set (Sum.inl z₁.1.2) = _
      rw [elemPos_insert n _ _ _ h2c',
        if_neg (not_lt.mpr (le_of_lt (idxRank_inl_lt_inr n z₁.1.2 z₂))), Nat.add_zero,
        elemPos_erase n _ _ _ h2b', elemPos_erase n _ _ _ h2a]
    -- Z-positions
    have h4set_eq : ((S₁.1.erase (Sum.inl z₂.1.1)).erase (Sum.inl z₂.1.2)) =
        insert (Sum.inr z₁) ((((T.1.erase (Sum.inl z₂.1.1)).erase (Sum.inl z₂.1.2)).erase
          (Sum.inl z₁.1.1)).erase (Sum.inl z₁.1.2)) := by
      rw [hS1_eq]; ext x; simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hx2b, hx2a, rfl | ⟨hx1b, hx1a, hxT⟩⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx1b, hx1a, hx2b, hx2a, hxT⟩
      · rintro (rfl | ⟨hx1b, hx1a, hx2b, hx2a, hxT⟩)
        · exact ⟨by simp, by simp, Or.inl rfl⟩
        · exact ⟨hx2b, hx2a, Or.inr ⟨hx1b, hx1a, hxT⟩⟩
    have h4set_eq2 : ((S₂.1.erase (Sum.inl z₁.1.1)).erase (Sum.inl z₁.1.2)) =
        insert (Sum.inr z₂) ((((T.1.erase (Sum.inl z₁.1.1)).erase (Sum.inl z₁.1.2)).erase
          (Sum.inl z₂.1.1)).erase (Sum.inl z₂.1.2)) := by
      ext x; simp only [S₂, s₂_set, Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hx1b, hx1a, rfl | ⟨hx2b, hx2a, hxT⟩⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx2b, hx2a, hx1b, hx1a, hxT⟩
      · rintro (rfl | ⟨hx2b, hx2a, hx1b, hx1a, hxT⟩)
        · exact ⟨by simp, by simp, Or.inl rfl⟩
        · exact ⟨hx1b, hx1a, Or.inr ⟨hx2b, hx2a, hxT⟩⟩
    have h1a_in2 : Sum.inl z₁.1.1 ∈ (T.1.erase (Sum.inl z₂.1.1)).erase (Sum.inl z₂.1.2) :=
      Finset.mem_erase.mpr ⟨fun h => hd2 (Sum.inl.inj h),
        Finset.mem_erase.mpr ⟨fun h => hd1 (Sum.inl.inj h), h1a⟩⟩
    have h1b_in2 : Sum.inl z₁.1.2 ∈ ((T.1.erase (Sum.inl z₂.1.1)).erase (Sum.inl z₂.1.2)).erase (Sum.inl z₁.1.1) :=
      Finset.mem_erase.mpr ⟨hne1.symm, Finset.mem_erase.mpr ⟨fun h => hd4 (Sum.inl.inj h),
        Finset.mem_erase.mpr ⟨fun h => hd3 (Sum.inl.inj h), h1b⟩⟩⟩
    have h2a_in1 : Sum.inl z₂.1.1 ∈ (T.1.erase (Sum.inl z₁.1.1)).erase (Sum.inl z₁.1.2) :=
      Finset.mem_erase.mpr ⟨fun h => hd3 (Sum.inl.inj h).symm,
        Finset.mem_erase.mpr ⟨fun h => hd1 (Sum.inl.inj h).symm, h2a⟩⟩
    have h2b_in1 : Sum.inl z₂.1.2 ∈ ((T.1.erase (Sum.inl z₁.1.1)).erase (Sum.inl z₁.1.2)).erase (Sum.inl z₂.1.1) :=
      Finset.mem_erase.mpr ⟨hne2.symm, Finset.mem_erase.mpr ⟨fun h => hd4 (Sum.inl.inj h).symm,
        Finset.mem_erase.mpr ⟨fun h => hd2 (Sum.inl.inj h).symm, h2b⟩⟩⟩
    have hz1_not4 : Sum.inr z₁ ∉ (((T.1.erase (Sum.inl z₂.1.1)).erase (Sum.inl z₂.1.2)).erase
        (Sum.inl z₁.1.1)).erase (Sum.inl z₁.1.2) :=
      fun h => h1c (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))))
    have hz2_not4 : Sum.inr z₂ ∉ (((T.1.erase (Sum.inl z₁.1.1)).erase (Sum.inl z₁.1.2)).erase
        (Sum.inl z₂.1.1)).erase (Sum.inl z₂.1.2) :=
      fun h => h2c (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))))
    have hp_z2 : elemPos n ((S₁.1.erase (Sum.inl z₂.1.1)).erase (Sum.inl z₂.1.2)) (Sum.inr z₂) =
        elemPos n ((T.1.erase (Sum.inl z₂.1.1)).erase (Sum.inl z₂.1.2)) (Sum.inr z₂) - 2 +
          (if idxRank n (Sum.inr z₁) < idxRank n (Sum.inr z₂) then 1 else 0) := by
      rw [h4set_eq, elemPos_insert n _ _ _ hz1_not4,
        elemPos_erase n _ _ _ h1b_in2, elemPos_erase n _ _ _ h1a_in2,
        if_pos (idxRank_inl_lt_inr n z₁.1.2 z₂), if_pos (idxRank_inl_lt_inr n z₁.1.1 z₂)]
      omega
    have hp_z1 : elemPos n ((S₂.1.erase (Sum.inl z₁.1.1)).erase (Sum.inl z₁.1.2)) (Sum.inr z₁) =
        elemPos n ((T.1.erase (Sum.inl z₁.1.1)).erase (Sum.inl z₁.1.2)) (Sum.inr z₁) - 2 +
          (if idxRank n (Sum.inr z₂) < idxRank n (Sum.inr z₁) then 1 else 0) := by
      rw [h4set_eq2, elemPos_insert n _ _ _ hz2_not4,
        elemPos_erase n _ _ _ h2b_in1, elemPos_erase n _ _ _ h2a_in1,
        if_pos (idxRank_inl_lt_inr n z₂.1.2 z₁), if_pos (idxRank_inl_lt_inr n z₂.1.1 z₁)]
      omega
    -- Bounds so Nat subtraction doesn't underflow
    have hge_2a : (if idxRank n (Sum.inl z₁.1.1) < idxRank n (Sum.inl z₂.1.1) then 1 else 0) +
        (if idxRank n (Sum.inl z₁.1.2) < idxRank n (Sum.inl z₂.1.1) then 1 else 0) ≤
        elemPos n T.1 (Sum.inl z₂.1.1) := by
      have hsub : ({Sum.inl z₁.1.1, Sum.inl z₁.1.2} : Finset (FreeNilp2Idx n)).filter
          (fun y => idxRank n y < idxRank n (Sum.inl z₂.1.1)) ⊆
          T.1.filter (fun y => idxRank n y < idxRank n (Sum.inl z₂.1.1)) :=
        Finset.filter_subset_filter _ (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption)
      have hcard := Finset.card_le_card hsub
      rw [Finset.filter_insert, Finset.filter_singleton] at hcard
      by_cases c1 : idxRank n (Sum.inl z₁.1.1) < idxRank n (Sum.inl z₂.1.1) <;>
        by_cases c2 : idxRank n (Sum.inl z₁.1.2) < idxRank n (Sum.inl z₂.1.1) <;>
        simp [c1, c2, hne1] at hcard ⊢ <;> first | exact hcard | exact Finset.card_pos.mpr hcard
    have hge_2b : (if idxRank n (Sum.inl z₁.1.1) < idxRank n (Sum.inl z₂.1.2) then 1 else 0) +
        (if idxRank n (Sum.inl z₁.1.2) < idxRank n (Sum.inl z₂.1.2) then 1 else 0) ≤
        elemPos n T.1 (Sum.inl z₂.1.2) := by
      have hsub : ({Sum.inl z₁.1.1, Sum.inl z₁.1.2} : Finset (FreeNilp2Idx n)).filter
          (fun y => idxRank n y < idxRank n (Sum.inl z₂.1.2)) ⊆
          T.1.filter (fun y => idxRank n y < idxRank n (Sum.inl z₂.1.2)) :=
        Finset.filter_subset_filter _ (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption)
      have hcard := Finset.card_le_card hsub
      rw [Finset.filter_insert, Finset.filter_singleton] at hcard
      by_cases c1 : idxRank n (Sum.inl z₁.1.1) < idxRank n (Sum.inl z₂.1.2) <;>
        by_cases c2 : idxRank n (Sum.inl z₁.1.2) < idxRank n (Sum.inl z₂.1.2) <;>
        simp [c1, c2, hne1] at hcard ⊢ <;> first | exact hcard | exact Finset.card_pos.mpr hcard
    have hge_1a : (if idxRank n (Sum.inl z₂.1.1) < idxRank n (Sum.inl z₁.1.1) then 1 else 0) +
        (if idxRank n (Sum.inl z₂.1.2) < idxRank n (Sum.inl z₁.1.1) then 1 else 0) ≤
        elemPos n T.1 (Sum.inl z₁.1.1) := by
      have hsub : ({Sum.inl z₂.1.1, Sum.inl z₂.1.2} : Finset (FreeNilp2Idx n)).filter
          (fun y => idxRank n y < idxRank n (Sum.inl z₁.1.1)) ⊆
          T.1.filter (fun y => idxRank n y < idxRank n (Sum.inl z₁.1.1)) :=
        Finset.filter_subset_filter _ (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption)
      have hcard := Finset.card_le_card hsub
      rw [Finset.filter_insert, Finset.filter_singleton] at hcard
      by_cases c1 : idxRank n (Sum.inl z₂.1.1) < idxRank n (Sum.inl z₁.1.1) <;>
        by_cases c2 : idxRank n (Sum.inl z₂.1.2) < idxRank n (Sum.inl z₁.1.1) <;>
        simp [c1, c2, hne2] at hcard ⊢ <;> first | exact hcard | exact Finset.card_pos.mpr hcard
    have hge_1b : (if idxRank n (Sum.inl z₂.1.1) < idxRank n (Sum.inl z₁.1.2) then 1 else 0) +
        (if idxRank n (Sum.inl z₂.1.2) < idxRank n (Sum.inl z₁.1.2) then 1 else 0) ≤
        elemPos n T.1 (Sum.inl z₁.1.2) := by
      have hsub : ({Sum.inl z₂.1.1, Sum.inl z₂.1.2} : Finset (FreeNilp2Idx n)).filter
          (fun y => idxRank n y < idxRank n (Sum.inl z₁.1.2)) ⊆
          T.1.filter (fun y => idxRank n y < idxRank n (Sum.inl z₁.1.2)) :=
        Finset.filter_subset_filter _ (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption)
      have hcard := Finset.card_le_card hsub
      rw [Finset.filter_insert, Finset.filter_singleton] at hcard
      by_cases c1 : idxRank n (Sum.inl z₂.1.1) < idxRank n (Sum.inl z₁.1.2) <;>
        by_cases c2 : idxRank n (Sum.inl z₂.1.2) < idxRank n (Sum.inl z₁.1.2) <;>
        simp [c1, c2, hne2] at hcard ⊢ <;> first | exact hcard | exact Finset.card_pos.mpr hcard
    have hge_z2 : 2 ≤ elemPos n ((T.1.erase (Sum.inl z₂.1.1)).erase (Sum.inl z₂.1.2)) (Sum.inr z₂) := by
      have hsub : ({Sum.inl z₁.1.1, Sum.inl z₁.1.2} : Finset (FreeNilp2Idx n)) ⊆
          ((T.1.erase (Sum.inl z₂.1.1)).erase (Sum.inl z₂.1.2)).filter
            (fun y => idxRank n y < idxRank n (Sum.inr z₂)) := by
        intro x hx; simp at hx; rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨h1a_in2, idxRank_inl_lt_inr n z₁.1.1 z₂⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase h1b_in2, idxRank_inl_lt_inr n z₁.1.2 z₂⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne1] at this; exact this
    have hge_z1 : 2 ≤ elemPos n ((T.1.erase (Sum.inl z₁.1.1)).erase (Sum.inl z₁.1.2)) (Sum.inr z₁) := by
      have hsub : ({Sum.inl z₂.1.1, Sum.inl z₂.1.2} : Finset (FreeNilp2Idx n)) ⊆
          ((T.1.erase (Sum.inl z₁.1.1)).erase (Sum.inl z₁.1.2)).filter
            (fun y => idxRank n y < idxRank n (Sum.inr z₁)) := by
        intro x hx; simp at hx; rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨h2a_in1, idxRank_inl_lt_inr n z₂.1.1 z₁⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase h2b_in1, idxRank_inl_lt_inr n z₂.1.2 z₁⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne2] at this; exact this
    have hrz : idxRank n (Sum.inr z₁) ≠ idxRank n (Sum.inr z₂) :=
      fun h => hz12 (Sum.inr.inj (idxRank_injective n h))
    have hr1 : idxRank n (Sum.inl z₁.1.1) ≠ idxRank n (Sum.inl z₂.1.1) :=
      fun h => hd1 (Sum.inl.inj (idxRank_injective n h))
    have hr2 : idxRank n (Sum.inl z₁.1.1) ≠ idxRank n (Sum.inl z₂.1.2) :=
      fun h => hd2 (Sum.inl.inj (idxRank_injective n h))
    have hr3 : idxRank n (Sum.inl z₁.1.2) ≠ idxRank n (Sum.inl z₂.1.1) :=
      fun h => hd3 (Sum.inl.inj (idxRank_injective n h))
    have hr4 : idxRank n (Sum.inl z₁.1.2) ≠ idxRank n (Sum.inl z₂.1.2) :=
      fun h => hd4 (Sum.inl.inj (idxRank_injective n h))
    have hpair : ∀ a b : ℕ, a ≠ b → (if a < b then 1 else 0) + (if b < a then 1 else 0) = 1 := by
      intro a b hab; split_ifs <;> omega
    have hs1 := hpair _ _ hr1
    have hs2 := hpair _ _ hr2
    have hs3 := hpair _ _ hr3
    have hs4 := hpair _ _ hr4
    have hsz := hpair _ _ hrz
    rw [hp_S1_2a, hp_S1_2b, hp_S2_1a, hp_S2_1b, hp_z2, hp_z1]
    omega
  · change ∑ x ∈ nz, ceMatrixEntry n p U x * ceMatrixEntry n (p + 1) x T = 0
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]

private lemma ceBoundaries_le_ceCycles (K : Type) [Field K] (n p : ℕ) :
    ceBoundaries K n p ≤ ceCycles K n p := by
  cases p with
  | zero =>
    intro x _
    simp [ceCycles, ceBoundaryFrom]
  | succ p =>
    rintro _ ⟨x, rfl⟩
    simp only [ceCycles, ceBoundaryFrom, LinearMap.mem_ker]
    funext U
    simp only [ceBoundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    calc ∑ S : CEBasis n (p + 1), (ceMatrixEntry n p U S : K) *
            ∑ T : CEBasis n (p + 2), (ceMatrixEntry n (p + 1) S T : K) * x T
        = ∑ S : CEBasis n (p + 1), ∑ T : CEBasis n (p + 2),
            ((ceMatrixEntry n p U S * ceMatrixEntry n (p + 1) S T : ℤ) : K) * x T :=
          Finset.sum_congr rfl fun S _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun T _ => by rw [Int.cast_mul, mul_assoc]
      _ = ∑ T : CEBasis n (p + 2),
            ((∑ S : CEBasis n (p + 1), ceMatrixEntry n p U S * ceMatrixEntry n (p + 1) S T : ℤ) : K) *
              x T := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun T _ => by rw [Int.cast_sum, Finset.sum_mul]
      _ = 0 := Finset.sum_eq_zero fun T _ => by
          rw [ceMatrixEntry_comp_eq_zero n p U T, Int.cast_zero, zero_mul]

private lemma ceCoboundaries_le_ceCocycles (K : Type) [Field K] (n p : ℕ) :
    ceCoboundaries K n p ≤ ceCocycles K n p := by
  cases p with
  | zero =>
    rintro _ ⟨_, rfl⟩
    simp [ceCocycles, ceCoboundaryTo]
  | succ p =>
    rintro _ ⟨x, rfl⟩
    simp only [ceCocycles, ceCoboundaryTo, LinearMap.mem_ker]
    funext T
    simp only [ceCoboundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    calc ∑ S : CEBasis n (p + 1), (ceMatrixEntry n (p + 1) S T : K) *
            ∑ U : CEBasis n p, (ceMatrixEntry n p U S : K) * x U
        = ∑ S : CEBasis n (p + 1), ∑ U : CEBasis n p,
            ((ceMatrixEntry n p U S * ceMatrixEntry n (p + 1) S T : ℤ) : K) * x U :=
          Finset.sum_congr rfl fun S _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun U _ => by
              rw [Int.cast_mul]; ring
      _ = ∑ U : CEBasis n p,
            ((∑ S : CEBasis n (p + 1), ceMatrixEntry n p U S * ceMatrixEntry n (p + 1) S T : ℤ) : K) *
              x U := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun U _ => by rw [Int.cast_sum, Finset.sum_mul]
      _ = 0 := Finset.sum_eq_zero fun U _ => by
          rw [ceMatrixEntry_comp_eq_zero n p U T, Int.cast_zero, zero_mul]

private lemma finrank_ceBoundary_eq_coboundary (K : Type) [Field K] (n p : ℕ) :
    Module.finrank K (ceBoundary K n p).range = Module.finrank K (ceCoboundary K n p).range :=
  finrank_range_transpose_eq (K := K) (fun S T => (ceMatrixEntry n p S T : K))

private lemma finrank_ceBoundaryFrom_eq_coboundaryTo (K : Type) [Field K] (n p : ℕ) :
    Module.finrank K (ceBoundaryFrom K n p).range =
    Module.finrank K (ceCoboundaryTo K n p).range := by
  cases p with
  | zero => rfl
  | succ p => exact finrank_ceBoundary_eq_coboundary K n p

private lemma finrank_ceHomology_eq (K : Type) [Field K] (n p : ℕ) :
    Module.finrank K (ceHomology K n p) +
    Module.finrank K (ceBoundaryFrom K n p).range +
    Module.finrank K (ceBoundary K n p).range = Fintype.card (CEBasis n p) := by
  have h1 := finrank_homology_add (ceBoundaries_le_ceCycles K n p)
  change Module.finrank K (ceHomology K n p) + Module.finrank K (ceBoundary K n p).range =
    Module.finrank K (ceBoundaryFrom K n p).ker at h1
  have h2 := finrank_range_add_finrank_ker (ceBoundaryFrom K n p)
  rw [finrank_pi_card] at h2
  omega

private lemma finrank_ceCohomology_eq (K : Type) [Field K] (n p : ℕ) :
    Module.finrank K (ceCohomology K n p) +
    Module.finrank K (ceCoboundary K n p).range +
    Module.finrank K (ceCoboundaryTo K n p).range = Fintype.card (CEBasis n p) := by
  have h1 := finrank_homology_add (ceCoboundaries_le_ceCocycles K n p)
  change Module.finrank K (ceCohomology K n p) + Module.finrank K (ceCoboundaryTo K n p).range =
    Module.finrank K (ceCoboundary K n p).ker at h1
  have h2 := finrank_range_add_finrank_ker (ceCoboundary K n p)
  rw [finrank_pi_card] at h2
  omega

private lemma ceHomology_eq_cohomology (K : Type) [Field K] (n p : ℕ) :
    Module.finrank K (ceHomology K n p) = Module.finrank K (ceCohomology K n p) := by
  have h1 := finrank_ceHomology_eq K n p
  have h2 := finrank_ceCohomology_eq K n p
  have hr1 := finrank_ceBoundary_eq_coboundary K n p
  have hr2 := finrank_ceBoundaryFrom_eq_coboundaryTo K n p
  omega

/-- Complement map on `CEBasis` for Poincare duality. -/
private def ceBasisCompl (n p : ℕ) (hp : p ≤ n + n.choose 2) :
    CEBasis n p ≃ CEBasis n (n + n.choose 2 - p) where
  toFun S := ⟨S.1ᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
    rw [Finset.card_compl, card_freeNilp2Idx, (Finset.mem_powersetCard.mp S.2).2]⟩⟩
  invFun S := ⟨S.1ᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
    rw [Finset.card_compl, card_freeNilp2Idx, (Finset.mem_powersetCard.mp S.2).2]
    omega⟩⟩
  left_inv S := Subtype.ext (compl_compl S.1)
  right_inv S := Subtype.ext (compl_compl S.1)

private def hodgeSign (n : ℕ) (s : Finset (FreeNilp2Idx n)) : ℤ :=
  (-1 : ℤ) ^ (∑ x ∈ s, elemPos n Finset.univ x)

private lemma ceMatrixEntry_compl_sign (n p : ℕ) (hp : p + 1 ≤ n + n.choose 2)
    (S : CEBasis n p) (T : CEBasis n (p + 1)) :
    let D := n + n.choose 2
    let Sc : CEBasis n (D - p) := ceBasisCompl n p (by omega) S
    let Tc : CEBasis n (D - (p + 1)) := ceBasisCompl n (p + 1) hp T
    let Sc' : CEBasis n (D - (p + 1) + 1) :=
      ⟨Sc.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        have := (Finset.mem_powersetCard.mp Sc.2).2; omega⟩⟩
    hodgeSign n T.1 * ceMatrixEntry n p S T =
    -hodgeSign n S.1 * ceMatrixEntry n (D - (p + 1)) Tc Sc' := by
  intro D Sc Tc Sc'
  have hiff : ceMatrixEntry n p S T ≠ 0 ↔ ceMatrixEntry n (D - (p + 1)) Tc Sc' ≠ 0 := by
    rw [ceMatrixEntry_ne_zero_iff, ceMatrixEntry_ne_zero_iff]
    constructor
    · rintro ⟨z, h1, h2, h3, hS⟩
      have h1' : Sum.inl z.1.1 ∈ Sc'.1 := by
        change Sum.inl z.1.1 ∈ S.1ᶜ
        rw [Finset.mem_compl, hS]
        intro h; rcases Finset.mem_insert.mp h with h' | h'
        · exact absurd h' (by simp)
        · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase h')).1 rfl
      have h2' : Sum.inl z.1.2 ∈ Sc'.1 := by
        change Sum.inl z.1.2 ∈ S.1ᶜ
        rw [Finset.mem_compl, hS]
        intro h; rcases Finset.mem_insert.mp h with h' | h'
        · exact absurd h' (by simp)
        · exact (Finset.mem_erase.mp h').1 rfl
      have h3' : Sum.inr z ∉ Sc'.1 := by
        change Sum.inr z ∉ S.1ᶜ
        rw [Finset.mem_compl, not_not, hS]; exact Finset.mem_insert_self _ _
      refine ⟨z, h1', h2', h3', ?_⟩
      ext x
      change x ∈ T.1ᶜ ↔ x ∈ insert (Sum.inr z) ((S.1ᶜ.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2))
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_erase, hS]
      by_cases hxz : x = Sum.inr z
      · subst hxz; simp [h3]
      · by_cases hx1 : x = Sum.inl z.1.1
        · subst hx1; simp [h1]
        · by_cases hx2 : x = Sum.inl z.1.2
          · subst hx2; simp [h2]
          · simp [hxz, hx1, hx2]
    · rintro ⟨z, h1', h2', h3', hTc⟩
      have h1 : Sum.inl z.1.1 ∈ T.1 := by
        by_contra h
        have hm : Sum.inl z.1.1 ∈ Tc.1 := Finset.mem_compl.mpr h
        rw [hTc] at hm
        rcases Finset.mem_insert.mp hm with h' | h'
        · exact absurd h' (by simp)
        · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase h')).1 rfl
      have h2 : Sum.inl z.1.2 ∈ T.1 := by
        by_contra h
        have hm : Sum.inl z.1.2 ∈ Tc.1 := Finset.mem_compl.mpr h
        rw [hTc] at hm
        rcases Finset.mem_insert.mp hm with h' | h'
        · exact absurd h' (by simp)
        · exact (Finset.mem_erase.mp h').1 rfl
      have h3 : Sum.inr z ∉ T.1 := by
        intro h
        have hm : Sum.inr z ∈ Tc.1 := by rw [hTc]; exact Finset.mem_insert_self _ _
        exact (Finset.mem_compl.mp hm) h
      refine ⟨z, h1, h2, h3, ?_⟩
      ext x
      have hx_iff : x ∉ T.1 ↔ x = Sum.inr z ∨ (x ≠ Sum.inl z.1.2 ∧ x ≠ Sum.inl z.1.1 ∧ x ∉ S.1) := by
        have := Finset.ext_iff.mp hTc x
        simpa only [Tc, Sc', Sc, ceBasisCompl, Equiv.coe_fn_mk, Finset.mem_compl,
          Finset.mem_insert, Finset.mem_erase] using this
      simp only [Finset.mem_insert, Finset.mem_erase]
      by_cases hxz : x = Sum.inr z
      · subst hxz
        have : Sum.inr z ∈ S.1 := by
          change Sum.inr z ∉ S.1ᶜ at h3'; simpa using h3'
        simp [this]
      · by_cases hx1 : x = Sum.inl z.1.1
        · subst hx1
          have : Sum.inl z.1.1 ∉ S.1 := by
            change Sum.inl z.1.1 ∈ S.1ᶜ at h1'; simpa using h1'
          simp [this]
        · by_cases hx2 : x = Sum.inl z.1.2
          · subst hx2
            have : Sum.inl z.1.2 ∉ S.1 := by
              change Sum.inl z.1.2 ∈ S.1ᶜ at h2'; simpa using h2'
            simp [this]
          · simp [hxz, hx1, hx2] at hx_iff ⊢
            tauto
  by_cases hnz : ceMatrixEntry n p S T = 0
  · have hnz' : ceMatrixEntry n (D - (p + 1)) Tc Sc' = 0 := by
      by_contra h; exact hiff.mpr h hnz
    rw [hnz, hnz', mul_zero, mul_zero]
  · rcases (ceMatrixEntry_ne_zero_iff n p S T).mp hnz with ⟨z, h1, h2, h3, hS⟩
    have h1' : Sum.inl z.1.1 ∈ Sc'.1 := by
      change Sum.inl z.1.1 ∈ S.1ᶜ; rw [Finset.mem_compl, hS]
      intro h; rcases Finset.mem_insert.mp h with h' | h'
      · exact absurd h' (by simp)
      · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase h')).1 rfl
    have h2' : Sum.inl z.1.2 ∈ Sc'.1 := by
      change Sum.inl z.1.2 ∈ S.1ᶜ; rw [Finset.mem_compl, hS]
      intro h; rcases Finset.mem_insert.mp h with h' | h'
      · exact absurd h' (by simp)
      · exact (Finset.mem_erase.mp h').1 rfl
    have h3' : Sum.inr z ∉ Sc'.1 := by
      change Sum.inr z ∉ S.1ᶜ; rw [Finset.mem_compl, not_not, hS]; exact Finset.mem_insert_self _ _
    have hTc : Tc.1 = insert (Sum.inr z) ((Sc'.1.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2)) := by
      ext x
      change x ∈ T.1ᶜ ↔ x ∈ insert (Sum.inr z) ((S.1ᶜ.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2))
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_erase, hS]
      by_cases hxz : x = Sum.inr z
      · subst hxz; simp [h3]
      · by_cases hx1 : x = Sum.inl z.1.1
        · subst hx1; simp [h1]
        · by_cases hx2 : x = Sum.inl z.1.2
          · subst hx2; simp [h2]
          · simp [hxz, hx1, hx2]
    rw [ceMatrixEntry_eq_single n p S T z h1 h2 h3 hS,
        ceMatrixEntry_eq_single n (D - (p + 1)) Tc Sc' z h1' h2' h3' hTc]
    simp only [hodgeSign]
    rw [← pow_add, show -((-1 : ℤ) ^ (∑ x ∈ S.1, elemPos n Finset.univ x)) *
      (-1 : ℤ) ^ (elemPos n Sc'.1 (Sum.inl z.1.1) + elemPos n Sc'.1 (Sum.inl z.1.2) +
        elemPos n ((Sc'.1.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2)) (Sum.inr z)) =
      (-1 : ℤ) ^ (1 + (∑ x ∈ S.1, elemPos n Finset.univ x) +
        (elemPos n Sc'.1 (Sum.inl z.1.1) + elemPos n Sc'.1 (Sum.inl z.1.2) +
          elemPos n ((Sc'.1.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2)) (Sum.inr z))) by
      simp only [pow_add, pow_one]; ring]
    apply neg_one_pow_eq_of_mod2
    -- Relate sum over T and sum over S
    have hne : (Sum.inl z.1.1 : FreeNilp2Idx n) ≠ Sum.inl z.1.2 :=
      fun h => ne_of_lt z.2 (Sum.inl.inj h)
    have hsum_rel : (∑ x ∈ S.1, elemPos n Finset.univ x) +
        elemPos n Finset.univ (Sum.inl z.1.1) + elemPos n Finset.univ (Sum.inl z.1.2) =
        (∑ x ∈ T.1, elemPos n Finset.univ x) + elemPos n Finset.univ (Sum.inr z) := by
      have h12 : Sum.inl z.1.2 ∈ T.1.erase (Sum.inl z.1.1) := Finset.mem_erase.mpr ⟨hne.symm, h2⟩
      have h3e : Sum.inr z ∉ (T.1.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2) :=
        fun h => h3 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      rw [hS, Finset.sum_insert h3e]
      have hs1 := Finset.sum_erase_add (T.1.erase (Sum.inl z.1.1)) (elemPos n Finset.univ) h12
      have hs2 := Finset.sum_erase_add T.1 (elemPos n Finset.univ) h1
      rw [← hs2, ← hs1]; ring
    -- Complement position sums
    have hcompl_card : ∀ (A : Finset (FreeNilp2Idx n)) (x : FreeNilp2Idx n),
        elemPos n A x + elemPos n Aᶜ x = elemPos n Finset.univ x := by
      intro A x
      simp only [elemPos]
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl,
          Finset.mem_univ, true_and]
        by_cases hy : y ∈ A <;> simp [hy]
      · rw [Finset.disjoint_left]; intro y hy1 hy2
        exact (Finset.mem_compl.mp (Finset.mem_filter.mp hy2).1) (Finset.mem_filter.mp hy1).1
    have hp1 : elemPos n T.1 (Sum.inl z.1.1) + elemPos n Sc'.1 (Sum.inl z.1.1) =
        elemPos n Finset.univ (Sum.inl z.1.1) := by
      have hTS : elemPos n T.1 (Sum.inl z.1.1) = elemPos n S.1 (Sum.inl z.1.1) := by
        simp only [elemPos]; congr 1; ext y
        simp only [Finset.mem_filter, hS, Finset.mem_insert, Finset.mem_erase]
        constructor
        · intro ⟨hyT, hylt⟩
          have hy1 : y ≠ Sum.inl z.1.1 := fun h => by rw [h] at hylt; exact lt_irrefl _ hylt
          have hy2 : y ≠ Sum.inl z.1.2 := fun h => by
            rw [h] at hylt; simp only [idxRank] at hylt; exact not_lt.mpr (le_of_lt z.2) hylt
          exact ⟨Or.inr ⟨hy2, hy1, hyT⟩, hylt⟩
        · intro ⟨hyS, hylt⟩
          rcases hyS with rfl | ⟨_, _, hyT⟩
          · exact absurd (idxRank_inl_lt_inr n z.1.1 z) (not_lt.mpr (le_of_lt hylt))
          · exact ⟨hyT, hylt⟩
      rw [hTS]; exact hcompl_card S.1 (Sum.inl z.1.1)
    have hp2 : elemPos n T.1 (Sum.inl z.1.2) + elemPos n Sc'.1 (Sum.inl z.1.2) =
        elemPos n Finset.univ (Sum.inl z.1.2) + 1 := by
      have hTS : elemPos n T.1 (Sum.inl z.1.2) = elemPos n S.1 (Sum.inl z.1.2) + 1 := by
        have h1_notS : Sum.inl z.1.1 ∉ S.1 := by
          rw [hS]; intro h; rcases Finset.mem_insert.mp h with h' | h'
          · exact absurd h' (by simp)
          · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase h')).1 rfl
        have hfilt : T.1.filter (fun y => idxRank n y < idxRank n (Sum.inl z.1.2)) =
            insert (Sum.inl z.1.1) (S.1.filter (fun y => idxRank n y < idxRank n (Sum.inl z.1.2))) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_insert, hS, Finset.mem_erase]
          constructor
          · intro ⟨hyT, hylt⟩
            by_cases hy1 : y = Sum.inl z.1.1
            · exact Or.inl hy1
            · have hy2 : y ≠ Sum.inl z.1.2 := fun h => by rw [h] at hylt; exact lt_irrefl _ hylt
              exact Or.inr ⟨Or.inr ⟨hy2, hy1, hyT⟩, hylt⟩
          · rintro (rfl | ⟨rfl | ⟨_, _, hyT⟩, hylt⟩)
            · exact ⟨h1, z.2⟩
            · exact absurd (idxRank_inl_lt_inr n z.1.2 z) (not_lt.mpr (le_of_lt hylt))
            · exact ⟨hyT, hylt⟩
        simp only [elemPos, hfilt]
        rw [Finset.card_insert_of_notMem (fun h => h1_notS (Finset.mem_filter.mp h).1)]
      rw [hTS]
      have := hcompl_card S.1 (Sum.inl z.1.2)
      change elemPos n S.1 (Sum.inl z.1.2) + 1 + elemPos n S.1ᶜ (Sum.inl z.1.2) =
        elemPos n Finset.univ (Sum.inl z.1.2) + 1
      omega
    have hp3 : elemPos n ((T.1.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2)) (Sum.inr z) +
        elemPos n ((Sc'.1.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2)) (Sum.inr z) + 2 =
        elemPos n Finset.univ (Sum.inr z) := by
      have hTS : elemPos n ((T.1.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2)) (Sum.inr z) =
          elemPos n S.1 (Sum.inr z) := by
        have h3e : Sum.inr z ∉ (T.1.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2) :=
          fun h => h3 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
        rw [hS, elemPos_insert n _ _ _ h3e, if_neg (lt_irrefl _)]; exact (Nat.add_zero _).symm
      have hSc_er : elemPos n ((Sc'.1.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2)) (Sum.inr z) + 2 =
          elemPos n Sc'.1 (Sum.inr z) := by
        have h2e : Sum.inl z.1.2 ∈ Sc'.1.erase (Sum.inl z.1.1) := Finset.mem_erase.mpr ⟨hne.symm, h2'⟩
        rw [elemPos_erase n _ _ _ h2e, elemPos_erase n _ _ _ h1',
          if_pos (idxRank_inl_lt_inr n z.1.2 z), if_pos (idxRank_inl_lt_inr n z.1.1 z)]
        have hge2 : 2 ≤ elemPos n Sc'.1 (Sum.inr z) := by
          have hsub : ({Sum.inl z.1.1, Sum.inl z.1.2} : Finset (FreeNilp2Idx n)) ⊆
              Sc'.1.filter (fun y => idxRank n y < idxRank n (Sum.inr z)) := by
            intro x hx; simp at hx; rcases hx with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨h1', idxRank_inl_lt_inr n z.1.1 z⟩
            · exact Finset.mem_filter.mpr ⟨h2', idxRank_inl_lt_inr n z.1.2 z⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_pair hne] at this; exact this
        omega
      rw [hTS, add_assoc, hSc_er]
      exact hcompl_card S.1 (Sum.inr z)
    omega

private lemma ceBoundary_rank_poincare (K : Type) [Field K] (n p : ℕ) (hp : p + 1 ≤ n + n.choose 2) :
    Module.finrank K (ceBoundary K n p).range =
    Module.finrank K (ceBoundary K n (n + n.choose 2 - (p + 1))).range := by
  let D := n + n.choose 2
  let q := D - (p + 1)
  have hq : q + 1 = D - p := by omega
  let eS : CEChain K n p ≃ₗ[K] CEChain K n (q + 1) :=
    { toFun := fun x A => (hodgeSign n A.1ᶜ : K) * x ⟨A.1ᶜ, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_compl, card_freeNilp2Idx,
          (Finset.mem_powersetCard.mp A.2).2]; omega⟩⟩
      invFun := fun y S => (hodgeSign n S.1 : K) * y ⟨S.1ᶜ, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_compl, card_freeNilp2Idx,
          (Finset.mem_powersetCard.mp S.2).2]; omega⟩⟩
      left_inv := fun x => funext fun S => by
        have hsq : (hodgeSign n S.1 : K) * (hodgeSign n S.1 : K) = 1 := by
          simp only [hodgeSign, ← Int.cast_mul, ← pow_add, ← two_mul, pow_mul]
          norm_num
        have hc : S.1ᶜᶜ = S.1 := compl_compl S.1
        simp only [hc, ← mul_assoc, hsq, one_mul]
      right_inv := fun y => funext fun A => by
        have hsq : (hodgeSign n A.1ᶜ : K) * (hodgeSign n A.1ᶜ : K) = 1 := by
          simp only [hodgeSign, ← Int.cast_mul, ← pow_add, ← two_mul, pow_mul]
          norm_num
        have hc : A.1ᶜᶜ = A.1 := compl_compl A.1
        simp only [hc, ← mul_assoc, hsq, one_mul]
      map_add' := fun _ _ => funext fun _ => mul_add _ _ _
      map_smul' := fun _ _ => funext fun _ => mul_left_comm _ _ _ }
  let eT : CEChain K n (p + 1) ≃ₗ[K] CEChain K n q :=
    { toFun := fun x B => -(hodgeSign n B.1ᶜ : K) * x ⟨B.1ᶜ, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_compl, card_freeNilp2Idx,
          (Finset.mem_powersetCard.mp B.2).2]; omega⟩⟩
      invFun := fun y T => -(hodgeSign n T.1 : K) * y ⟨T.1ᶜ, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_compl, card_freeNilp2Idx,
          (Finset.mem_powersetCard.mp T.2).2]⟩⟩
      left_inv := fun x => funext fun T => by
        have hsq : (-(hodgeSign n T.1 : K)) * (-(hodgeSign n T.1 : K)) = 1 := by
          simp only [neg_mul_neg, hodgeSign, ← Int.cast_mul, ← pow_add, ← two_mul, pow_mul]
          norm_num
        have hc : T.1ᶜᶜ = T.1 := compl_compl T.1
        simp only [hc, ← mul_assoc, hsq, one_mul]
      right_inv := fun y => funext fun B => by
        have hsq : (-(hodgeSign n B.1ᶜ : K)) * (-(hodgeSign n B.1ᶜ : K)) = 1 := by
          simp only [neg_mul_neg, hodgeSign, ← Int.cast_mul, ← pow_add, ← two_mul, pow_mul]
          norm_num
        have hc : B.1ᶜᶜ = B.1 := compl_compl B.1
        simp only [hc, ← mul_assoc, hsq, one_mul]
      map_add' := fun _ _ => funext fun _ => mul_add _ _ _
      map_smul' := fun _ _ => funext fun _ => mul_left_comm _ _ _ }
  have hcomm : ∀ x : CEChain K n p,
      ceBoundary K n q (eS x) = eT (ceCoboundary K n p x) := by
    intro x
    funext Tc
    let T : CEBasis n (p + 1) := ⟨Tc.1ᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_compl, card_freeNilp2Idx, (Finset.mem_powersetCard.mp Tc.2).2]; omega⟩⟩
    simp only [ceBoundary, ceCoboundary, eS, eT, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.coe_mk]
    rw [Finset.mul_sum]
    refine Finset.sum_bij
      (fun Sc' _ => ⟨Sc'.1ᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_compl, card_freeNilp2Idx, (Finset.mem_powersetCard.mp Sc'.2).2]; omega⟩⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Subtype.ext (compl_injective (congrArg Subtype.val h)))
      (fun S _ => ⟨⟨S.1ᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_compl, card_freeNilp2Idx, (Finset.mem_powersetCard.mp S.2).2]; omega⟩⟩,
        Finset.mem_univ _, Subtype.ext (compl_compl S.1)⟩)
      (fun Sc' _ => ?_)
    let S : CEBasis n p := ⟨Sc'.1ᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_compl, card_freeNilp2Idx, (Finset.mem_powersetCard.mp Sc'.2).2]; omega⟩⟩
    have hsign := ceMatrixEntry_compl_sign n p hp S T
    have hTc_eq : ceBasisCompl n (p + 1) hp T = Tc := Subtype.ext (compl_compl Tc.1)
    have hSc_eq : (⟨(ceBasisCompl n p (by omega) S).1,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          have := (Finset.mem_powersetCard.mp (ceBasisCompl n p (by omega) S).2).2; omega⟩⟩ :
        CEBasis n (q + 1)) = Sc' := Subtype.ext (compl_compl Sc'.1)
    dsimp only at hsign; rw [hTc_eq, hSc_eq] at hsign
    have hsignK : (hodgeSign n T.1 : K) * (ceMatrixEntry n p S T : K) =
        -(hodgeSign n S.1 : K) * (ceMatrixEntry n q Tc Sc' : K) := by
      have := congrArg (Int.cast (R := K)) hsign
      simpa only [Int.cast_mul, Int.cast_neg] using this
    have hneg : (ceMatrixEntry n q Tc Sc' : K) * (hodgeSign n S.1 : K) =
        -(hodgeSign n T.1 : K) * (ceMatrixEntry n p S T : K) := by
      have h1 := congrArg Neg.neg hsignK
      simp only [neg_mul, neg_neg] at h1
      rw [mul_comm, ← h1, neg_mul]
    calc (ceMatrixEntry n q Tc Sc' : K) * ((hodgeSign n S.1 : K) * x S)
        = ((ceMatrixEntry n q Tc Sc' : K) * (hodgeSign n S.1 : K)) * x S := (mul_assoc ..).symm
      _ = (-(hodgeSign n T.1 : K) * (ceMatrixEntry n p S T : K)) * x S := by rw [hneg]
      _ = -(hodgeSign n T.1 : K) * ((ceMatrixEntry n p S T : K) * x S) := mul_assoc ..
  have hrange : (ceBoundary K n q).range = Submodule.map eT.toLinearMap (ceCoboundary K n p).range := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨ceCoboundary K n p (eS.symm w), ⟨eS.symm w, rfl⟩, ?_⟩
      rw [← hcomm, eS.apply_symm_apply]
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨eS x, hcomm x⟩
  rw [finrank_ceBoundary_eq_coboundary, hrange]
  have heq : (ceCoboundary K n p).range ≃ₗ[K] Submodule.map eT.toLinearMap (ceCoboundary K n p).range :=
    eT.submoduleMap (ceCoboundary K n p).range
  exact LinearEquiv.finrank_eq heq

private lemma ceHomology_poincare (K : Type) [Field K] (n p : ℕ) (hp : p ≤ n + n.choose 2) :
    Module.finrank K (ceHomology K n p) =
    Module.finrank K (ceHomology K n (n + n.choose 2 - p)) := by
  let D := n + n.choose 2
  have hcard : Fintype.card (CEBasis n p) = Fintype.card (CEBasis n (D - p)) :=
    Fintype.card_congr (ceBasisCompl n p hp)
  have h1 := finrank_ceHomology_eq K n p
  have h2 := finrank_ceHomology_eq K n (D - p)
  have hr_out : Module.finrank K (ceBoundary K n p).range =
      Module.finrank K (ceBoundaryFrom K n (D - p)).range := by
    by_cases hpD : p = D
    · subst hpD
      have h0 : D - D = 0 := Nat.sub_self D
      rw [h0]
      have hcard0 : Fintype.card (CEBasis n (D + 1)) = 0 := by
        rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, card_freeNilp2Idx]
        exact Nat.choose_eq_zero_of_lt (by omega)
      have hzero : ∀ x : CEChain K n (D + 1), x = 0 := fun x =>
        funext fun T => (Fintype.card_eq_zero_iff.mp hcard0).elim T
      have hbot : (ceBoundary K n D).range = ⊥ := by
        rw [eq_bot_iff]; rintro _ ⟨x, rfl⟩; rw [hzero x, map_zero]; rfl
      rw [finrank_eq_zero_of_eq_bot hbot, ceBoundaryFrom, finrank_range_zero_eq]
    · have hlt : p + 1 ≤ D := by omega
      have hdp : D - p = (D - (p + 1)) + 1 := by omega
      rw [hdp, ceBoundaryFrom]
      exact ceBoundary_rank_poincare K n p hlt
  have hr_in : Module.finrank K (ceBoundaryFrom K n p).range =
      Module.finrank K (ceBoundary K n (D - p)).range := by
    by_cases hp0 : p = 0
    · subst hp0
      have hcard0 : Fintype.card (CEBasis n (D + 1)) = 0 := by
        rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, card_freeNilp2Idx]
        exact Nat.choose_eq_zero_of_lt (by omega)
      have hzero : ∀ x : CEChain K n (D + 1), x = 0 := fun x =>
        funext fun T => (Fintype.card_eq_zero_iff.mp hcard0).elim T
      have hbot : (ceBoundary K n (D - 0)).range = ⊥ := by
        rw [Nat.sub_zero, eq_bot_iff]; rintro _ ⟨x, rfl⟩; rw [hzero x, map_zero]; rfl
      rw [finrank_eq_zero_of_eq_bot hbot, ceBoundaryFrom, finrank_range_zero_eq]
    · have hq : (D - p) + 1 ≤ D := by omega
      have hp_eq : D - ((D - p) + 1) = p - 1 := by omega
      have hps : p = (p - 1) + 1 := by omega
      have hsym := ceBoundary_rank_poincare K n (D - p) hq
      rw [hp_eq] at hsym
      conv_lhs => rw [hps, ceBoundaryFrom]
      exact hsym.symm
  change Module.finrank K (ceHomology K n p) = Module.finrank K (ceHomology K n (D - p))
  omega

private lemma ceHomology_euler_char (K : Type) [Field K] (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Finset.range (n + n.choose 2 + 1),
      (-1 : ℤ) ^ p * (Module.finrank K (ceHomology K n p) : ℤ) = 0 := by
  let D := n + n.choose 2
  have hD : 1 ≤ D := by omega
  let r : ℕ → ℤ := fun p => (Module.finrank K (ceBoundaryFrom K n p).range : ℤ)
  have hr0 : r 0 = 0 := by change (Module.finrank K (LinearMap.range (0 : CEChain K n 0 →ₗ[K] CEChain K n 0)) : ℤ) = 0; rw [finrank_range_zero_eq, Nat.cast_zero]
  have hrD1 : r (D + 1) = 0 := by
    simp only [r, ceBoundaryFrom]
    have hcard0 : Fintype.card (CEBasis n (D + 1)) = 0 := by
      rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, card_freeNilp2Idx]
      exact Nat.choose_eq_zero_of_lt (by omega)
    have hzero : ∀ x : CEChain K n (D + 1), x = 0 := fun x =>
      funext fun T => (Fintype.card_eq_zero_iff.mp hcard0).elim T
    have hbot : (ceBoundary K n D).range = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨x, rfl⟩; rw [hzero x, map_zero]; rfl
    change (Module.finrank K (ceBoundary K n D).range : ℤ) = 0
    rw [finrank_eq_zero_of_eq_bot hbot, Nat.cast_zero]
  have hterm : ∀ p, (-1 : ℤ) ^ p * (Module.finrank K (ceHomology K n p) : ℤ) =
      (-1 : ℤ) ^ p * (D.choose p : ℤ) - ((-1 : ℤ) ^ p * r p - (-1 : ℤ) ^ (p + 1) * r (p + 1)) := by
    intro p
    have h1 := finrank_ceHomology_eq K n p
    have hc : Fintype.card (CEBasis n p) = D.choose p := by
      rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, card_freeNilp2Idx]
    have h1z : (Module.finrank K (ceHomology K n p) : ℤ) =
        (D.choose p : ℤ) - r p - r (p + 1) := by
      rw [hc] at h1
      change (Module.finrank K (ceHomology K n p) : ℤ) =
        (D.choose p : ℤ) - (Module.finrank K (ceBoundaryFrom K n p).range : ℤ) -
        (Module.finrank K (ceBoundary K n p).range : ℤ)
      omega
    rw [h1z, pow_succ]
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  have htele : ∑ p ∈ Finset.range (D + 1), ((-1 : ℤ) ^ p * r p - (-1 : ℤ) ^ (p + 1) * r (p + 1)) = 0 := by
    have ht := Finset.sum_range_sub' (fun p => (-1 : ℤ) ^ p * r p) (D + 1)
    rw [hr0, hrD1] at ht
    simpa using ht
  have hbinom : ∑ p ∈ Finset.range (D + 1), (-1 : ℤ) ^ p * (D.choose p : ℤ) = 0 := by
    have h := add_pow (-1 : ℤ) (1 : ℤ) D
    rw [neg_add_cancel, zero_pow (by omega : D ≠ 0)] at h
    simpa [mul_comm] using h.symm
  rw [htele, hbinom, sub_zero]

/-! ### Part 4: Sigg's Chevalley-Eilenberg Laplacian & Hodge Decomposition -/

private lemma sigg_laplacian_hodge (K : Type) [Field K] (n : ℕ)
    (σ : K →+* K) (hσ : ∀ x, σ (σ x) = x)
    (hpos : ∀ (m : ℕ) (v : Fin m → K), (∑ i, σ (v i) * v i) = 0 → v = 0) (p : ℕ) :
    LinearMap.ker (ceLaplacian K n p) = ceCycles K n p ⊓ ceCocycles K n p ∧
    LinearMap.ker (ceLaplacian K n p) ⊔ ceBoundaries K n p ⊔ ceCoboundaries K n p = ⊤ ∧
    Module.finrank K (ceHomology K n p) =
      Module.finrank K (LinearMap.ker (ceLaplacian K n p)) := by
  have hpos_fintype : ∀ {ι : Type} [Fintype ι] (v : ι → K),
      (∑ i, σ (v i) * v i) = 0 → v = 0 := by
    intro ι _ v hv
    let e := Fintype.equivFin ι
    have hv' : (∑ i : Fin (Fintype.card ι), σ (v (e.symm i)) * v (e.symm i)) = 0 := by
      rw [← hv]
      exact Equiv.sum_comp e.symm (fun x => σ (v x) * v x)
    have h0 := hpos (Fintype.card ι) (fun i => v (e.symm i)) hv'
    funext x
    have := congrFun h0 (e x)
    simpa using this
  have hpos_pair : ∀ {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (u : ι₁ → K) (v : ι₂ → K),
      (∑ i, σ (u i) * u i) + (∑ j, σ (v j) * v j) = 0 → u = 0 ∧ v = 0 := by
    intro ι₁ ι₂ _ _ u v huv
    have hsum : (∑ s : ι₁ ⊕ ι₂, σ (Sum.elim u v s) * Sum.elim u v s) = 0 := by
      rw [Fintype.sum_sum_type]; exact huv
    have h0 := hpos_fintype (Sum.elim u v) hsum
    exact ⟨funext fun i => congrFun h0 (Sum.inl i), funext fun j => congrFun h0 (Sum.inr j)⟩
  have hadj : ∀ (q : ℕ) (x : CEChain K n (q + 1)) (y : CEChain K n q),
      ∑ S : CEBasis n q, σ (ceBoundary K n q x S) * y S =
      ∑ T : CEBasis n (q + 1), σ (x T) * ceCoboundary K n q y T := by
    intro q x y
    simp only [ceBoundary, ceCoboundary, LinearMap.coe_mk, AddHom.coe_mk]
    calc ∑ S : CEBasis n q, σ (∑ T : CEBasis n (q + 1), (ceMatrixEntry n q S T : K) * x T) * y S
        = ∑ S : CEBasis n q, ∑ T : CEBasis n (q + 1),
            σ (x T) * ((ceMatrixEntry n q S T : K) * y S) :=
          Finset.sum_congr rfl fun S _ => by
            rw [map_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun T _ => by
              rw [map_mul, map_intCast]; ring
      _ = ∑ T : CEBasis n (q + 1), σ (x T) * ∑ S : CEBasis n q, (ceMatrixEntry n q S T : K) * y S := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun T _ => (Finset.mul_sum ..).symm
  have hadj_sym : ∀ (q : ℕ) (x : CEChain K n q) (y : CEChain K n (q + 1)),
      ∑ T : CEBasis n (q + 1), σ (ceCoboundary K n q x T) * y T =
      ∑ S : CEBasis n q, σ (x S) * ceBoundary K n q y S := by
    intro q x y
    have h := congrArg σ (hadj q y x)
    simp only [map_sum, map_mul, hσ] at h
    calc ∑ T, σ (ceCoboundary K n q x T) * y T
        = ∑ T, y T * σ (ceCoboundary K n q x T) := Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = ∑ S, ceBoundary K n q y S * σ (x S) := h.symm
      _ = ∑ S, σ (x S) * ceBoundary K n q y S := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hker_lap : LinearMap.ker (ceLaplacian K n p) = ceCycles K n p ⊓ ceCocycles K n p := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_inf, ceCycles, ceCocycles]
    constructor
    · intro hlap
      cases p with
      | zero =>
        simp only [ceLaplacian, LinearMap.comp_apply] at hlap
        have hpair : ∑ T : CEBasis n 1, σ (ceCoboundary K n 0 x T) * ceCoboundary K n 0 x T = 0 := by
          rw [hadj_sym, hlap]
          exact Finset.sum_eq_zero fun _ _ => by simp
        exact ⟨by simp [ceBoundaryFrom], hpos_fintype _ hpair⟩
      | succ q =>
        simp only [ceLaplacian, LinearMap.add_apply, LinearMap.comp_apply] at hlap
        have hpair :
            (∑ T : CEBasis n (q + 2), σ (ceCoboundary K n (q + 1) x T) * ceCoboundary K n (q + 1) x T) +
            (∑ S : CEBasis n q, σ (ceBoundary K n q x S) * ceBoundary K n q x S) = 0 := by
          rw [hadj_sym, hadj, ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun A _ => ?_
          rw [← mul_add]
          have hA : ceBoundary K n (q + 1) (ceCoboundary K n (q + 1) x) A +
              ceCoboundary K n q (ceBoundary K n q x) A = 0 := congrFun hlap A
          rw [hA, mul_zero]
        have ⟨h1, h2⟩ := hpos_pair _ _ hpair
        exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      cases p with
      | zero => simp [ceLaplacian, h2]
      | succ q =>
        simp only [ceBoundaryFrom] at h1
        simp [ceLaplacian, h1, h2]
  -- Orthogonality: im ∂_{p+1} ⊥ im d^{p-1} and ker Δ_p ⊥ (im ∂_{p+1} ⊔ im d^{p-1})
  have hdisj_bd : ceBoundaries K n p ⊓ ceCoboundaries K n p = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    have hx : ∑ A : CEBasis n p, σ (x A) * x A = 0 := by
      cases p with
      | zero =>
        simp only [ceCoboundaryTo, LinearMap.zero_apply] at hv
        rw [← hv]; exact Finset.sum_eq_zero fun _ _ => by simp
      | succ q =>
        simp only [ceCoboundaryTo] at hv
        have hx_eq : ∑ A : CEBasis n (q + 1), σ (x A) * x A =
            ∑ A, σ (ceBoundary K n (q + 1) u A) * ceCoboundary K n q v A :=
          Finset.sum_congr rfl fun A _ =>
            congrArg₂ (· * ·) (congrArg σ (congrFun hu.symm A)) (congrFun hv.symm A)
        rw [hx_eq, ← hadj]
        have h0 : ceBoundary K n q (ceBoundary K n (q + 1) u) = 0 := by
          have := ceBoundaries_le_ceCycles K n (q + 1) ⟨u, rfl⟩
          simpa [ceCycles, ceBoundaryFrom] using this
        rw [h0]; exact Finset.sum_eq_zero fun _ _ => by simp
    exact hpos_fintype x hx
  have hdisj_ker : LinearMap.ker (ceLaplacian K n p) ⊓ (ceBoundaries K n p ⊔ ceCoboundaries K n p) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxker, hxsup⟩
    rw [hker_lap] at hxker
    rcases Submodule.mem_sup.mp hxsup with ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, hxy⟩
    have hx : ∑ A : CEBasis n p, σ (x A) * x A = 0 := by
      have hx_eq : ∑ A : CEBasis n p, σ (x A) * x A =
          (∑ A, σ (x A) * ceBoundary K n p u A) + (∑ A, σ (x A) * ceCoboundaryTo K n p v A) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun A _ => by rw [← mul_add, ← Pi.add_apply, hxy]
      have h1 : ∑ A, σ (x A) * ceBoundary K n p u A = 0 := by
        rw [← hadj_sym]
        have hx2 : ceCoboundary K n p x = 0 := hxker.2
        rw [hx2]; exact Finset.sum_eq_zero fun _ _ => by simp
      have h2 : ∑ A, σ (x A) * ceCoboundaryTo K n p v A = 0 := by
        cases p with
        | zero => simp [ceCoboundaryTo]
        | succ q =>
          simp only [ceCoboundaryTo]
          rw [← hadj]
          have hx1 : ceBoundary K n q x = 0 := hxker.1
          rw [hx1]; exact Finset.sum_eq_zero fun _ _ => by simp
      rw [hx_eq, h1, h2, add_zero]
    exact hpos_fintype x hx
  have hrange_le : (ceLaplacian K n p).range ≤ ceBoundaries K n p ⊔ ceCoboundaries K n p := by
    rintro _ ⟨x, rfl⟩
    cases p with
    | zero =>
      exact Submodule.mem_sup_left ⟨ceCoboundary K n 0 x, rfl⟩
    | succ q =>
      exact Submodule.add_mem_sup ⟨ceCoboundary K n (q + 1) x, rfl⟩ ⟨ceBoundary K n q x, rfl⟩
  have hfr_lap := finrank_range_add_finrank_ker (ceLaplacian K n p)
  have hfr_le : Module.finrank K (ceLaplacian K n p).range ≤
      Module.finrank K (ceBoundaries K n p ⊔ ceCoboundaries K n p : Submodule K _) :=
    Submodule.finrank_mono hrange_le
  have hfr_sup1 := finrank_sup_add_finrank_inf (ceBoundaries K n p) (ceCoboundaries K n p)
  rw [finrank_eq_zero_of_eq_bot hdisj_bd, add_zero] at hfr_sup1
  have hfr_sup2 := finrank_sup_add_finrank_inf (LinearMap.ker (ceLaplacian K n p))
    (ceBoundaries K n p ⊔ ceCoboundaries K n p)
  rw [finrank_eq_zero_of_eq_bot hdisj_ker, add_zero] at hfr_sup2
  have hfr_top : Module.finrank K (LinearMap.ker (ceLaplacian K n p) ⊔
      (ceBoundaries K n p ⊔ ceCoboundaries K n p) : Submodule K _) ≤
      Module.finrank K (CEChain K n p) :=
    Submodule.finrank_le _
  have hfr_eq : Module.finrank K (LinearMap.ker (ceLaplacian K n p) ⊔
      (ceBoundaries K n p ⊔ ceCoboundaries K n p) : Submodule K _) =
      Module.finrank K (CEChain K n p) := by omega
  have htop := eq_top_of_finrank_eq _ hfr_eq
  rw [← sup_assoc] at htop
  have hhom := finrank_ceHomology_eq K n p
  have hco := finrank_ceBoundaryFrom_eq_coboundaryTo K n p
  change Module.finrank K (ceBoundaries K n p ⊔ ceCoboundaries K n p : Submodule K _) =
    Module.finrank K (ceBoundary K n p).range + Module.finrank K (ceCoboundaryTo K n p).range at hfr_sup1
  rw [finrank_pi_card] at hfr_lap hfr_top hfr_eq
  exact ⟨hker_lap, htop, by omega⟩

/-! ### Part 5: Exact Closed-Form Betti Numbers H_0, H_1, H_2 & Profiles for n = 1, 2, 3 -/

private lemma ceBoundary_zero_eq_zero (K : Type) [Field K] (n : ℕ) :
    ceBoundary K n 0 = 0 := by
  apply LinearMap.ext; intro x; funext S
  change ∑ T : CEBasis n 1, (ceMatrixEntry n 0 S T : K) * x T = 0
  refine Finset.sum_eq_zero fun T _ => ?_
  have h0 : ceMatrixEntry n 0 S T = 0 := by
    by_contra hne
    rcases (ceMatrixEntry_ne_zero_iff n 0 S T).mp hne with ⟨z, h1, h2, _, _⟩
    have hcard : T.1.card = 1 := (Finset.mem_powersetCard.mp T.2).2
    have hsub : ({Sum.inl z.1.1, Sum.inl z.1.2} : Finset (FreeNilp2Idx n)) ⊆ T.1 := by
      intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption
    have hne' : (Sum.inl z.1.1 : FreeNilp2Idx n) ≠ Sum.inl z.1.2 :=
      fun h => ne_of_lt z.2 (Sum.inl.inj h)
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hne', hcard] at this
    omega
  rw [h0, Int.cast_zero, zero_mul]

private lemma finrank_ceHomology_zero (K : Type) [Field K] (n : ℕ) :
    Module.finrank K (ceHomology K n 0) = 1 := by
  have h := finrank_ceHomology_eq K n 0
  have h0 : Module.finrank K (ceBoundary K n 0).range = 0 := by
    rw [ceBoundary_zero_eq_zero]; exact finrank_range_zero_eq
  have h0' : Module.finrank K (ceBoundaryFrom K n 0).range = 0 := finrank_range_zero_eq
  rw [h0, h0'] at h
  have hc : Fintype.card (CEBasis n 0) = 1 := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Nat.choose_zero_right]
  omega

private lemma finrank_ceBoundary_one (K : Type) [Field K] (n : ℕ) :
    Module.finrank K (ceBoundary K n 1).range = n.choose 2 := by
  let W : Submodule K (CEChain K n 1) :=
    { carrier := { f | ∀ S : CEBasis n 1, ∀ i : Fin n, S.1 = {Sum.inl i} → f S = 0 }
      add_mem' := fun ha hb S i hS => by simp [ha S i hS, hb S i hS]
      zero_mem' := fun _ _ _ => rfl
      smul_mem' := fun c _ ha S i hS => by simp [ha S i hS] }
  have hrange : (ceBoundary K n 1).range = W := by
    ext f
    constructor
    · rintro ⟨x, rfl⟩ S i hS
      simp only [ceBoundary, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_eq_zero fun T _ => ?_
      have h0 : ceMatrixEntry n 1 S T = 0 := by
        by_contra hne
        rcases (ceMatrixEntry_ne_zero_iff n 1 S T).mp hne with ⟨z, _, _, _, hSz⟩
        have hm : Sum.inr z ∈ S.1 := by rw [hSz]; exact Finset.mem_insert_self _ _
        rw [hS, Finset.mem_singleton] at hm
        exact absurd hm (by simp)
      rw [h0, Int.cast_zero, zero_mul]
    · intro hf
      -- Construct preimage x supported on {inl z.1.1, inl z.1.2}
      let pairBasis : { p : Fin n × Fin n // p.1 < p.2 } → CEBasis n 2 := fun z =>
        ⟨{Sum.inl z.1.1, Sum.inl z.1.2}, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, Finset.card_pair (fun h => ne_of_lt z.2 (Sum.inl.inj h))⟩⟩
      let singBasis : { p : Fin n × Fin n // p.1 < p.2 } → CEBasis n 1 := fun z =>
        ⟨{Sum.inr z}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton _⟩⟩
      let x : CEChain K n 2 := fun T =>
        ∑ z : { p : Fin n × Fin n // p.1 < p.2 },
          if T = pairBasis z then (ceMatrixEntry n 1 (singBasis z) (pairBasis z) : K) * f (singBasis z)
          else 0
      refine ⟨x, funext fun S => ?_⟩
      have hcardS : S.1.card = 1 := (Finset.mem_powersetCard.mp S.2).2
      rcases Finset.card_eq_one.mp hcardS with ⟨a, ha⟩
      cases a with
      | inl i =>
        rw [hf S i ha]
        simp only [ceBoundary, LinearMap.coe_mk, AddHom.coe_mk]
        refine Finset.sum_eq_zero fun T _ => ?_
        have h0 : ceMatrixEntry n 1 S T = 0 := by
          by_contra hne
          rcases (ceMatrixEntry_ne_zero_iff n 1 S T).mp hne with ⟨z, _, _, _, hSz⟩
          have hm : Sum.inr z ∈ S.1 := by rw [hSz]; exact Finset.mem_insert_self _ _
          rw [ha, Finset.mem_singleton] at hm; exact absurd hm (by simp)
        rw [h0, Int.cast_zero, zero_mul]
      | inr z =>
        have hS_eq : S = singBasis z := Subtype.ext ha
        rw [hS_eq]
        simp only [ceBoundary, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single (pairBasis z)]
        · have hx_val : x (pairBasis z) =
              (ceMatrixEntry n 1 (singBasis z) (pairBasis z) : K) * f (singBasis z) := by
            simp only [x]
            rw [Finset.sum_eq_single z]
            · simp
            · intro w _ hwz
              rw [if_neg]
              intro heq
              have hmem1 : Sum.inl z.1.1 ∈ (pairBasis w).1 := by
                rw [← heq]; exact Finset.mem_insert_self _ _
              have hmem2 : Sum.inl z.1.2 ∈ (pairBasis w).1 := by
                rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              simp only [pairBasis, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq] at hmem1 hmem2
              rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
              · exact ne_of_lt z.2 (h1.trans h2.symm)
              · exact hwz (Subtype.ext (Prod.ext h1.symm h2.symm))
              · exact absurd (h1 ▸ h2 ▸ z.2) (not_lt.mpr (le_of_lt w.2))
              · exact ne_of_lt z.2 (h1.trans h2.symm)
            · intro h; exact absurd (Finset.mem_univ z) h
          have hstep : ceMatrixEntry n 1 (singBasis z) (pairBasis z) =
              (-1 : ℤ) ^ (elemPos n (pairBasis z).1 (Sum.inl z.1.1) +
                elemPos n (pairBasis z).1 (Sum.inl z.1.2) +
                elemPos n (((pairBasis z).1.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2)) (Sum.inr z)) := by
            apply ceMatrixEntry_eq_single
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            · simp [pairBasis]
            · ext y; simp only [singBasis, pairBasis, Finset.mem_singleton, Finset.mem_insert,
                Finset.mem_erase]
              constructor
              · intro h; exact Or.inl h
              · rintro (rfl | ⟨hy2, hy1, rfl | rfl⟩)
                · rfl
                · exact absurd rfl hy1
                · exact absurd rfl hy2
          have hsq : (ceMatrixEntry n 1 (singBasis z) (pairBasis z) : K) *
              (ceMatrixEntry n 1 (singBasis z) (pairBasis z) : K) = 1 := by
            rw [hstep, ← Int.cast_mul, ← pow_add, ← two_mul, pow_mul]; norm_num
          rw [hx_val, ← mul_assoc, hsq, one_mul]
        · intro T _ hTp
          have h0 : ceMatrixEntry n 1 (singBasis z) T = 0 := by
            by_contra hne
            rcases (ceMatrixEntry_ne_zero_iff n 1 (singBasis z) T).mp hne with ⟨w, h1, h2, _, hSw⟩
            have hwz : w = z := by
              have hm : Sum.inr w ∈ (singBasis z).1 := by rw [hSw]; exact Finset.mem_insert_self _ _
              exact Sum.inr.inj (Finset.mem_singleton.mp hm)
            subst hwz
            have hT_eq : T = pairBasis w := by
              apply Subtype.ext
              have hcardT : T.1.card = 2 := (Finset.mem_powersetCard.mp T.2).2
              have hsub : (pairBasis w).1 ⊆ T.1 := by
                intro a ha; simp only [pairBasis, Finset.mem_insert, Finset.mem_singleton] at ha
                rcases ha with rfl | rfl <;> assumption
              exact (Finset.eq_of_subset_of_card_le hsub (by
                rw [Finset.card_pair (fun h => ne_of_lt w.2 (Sum.inl.inj h)), hcardT])).symm
            exact hTp hT_eq
          rw [h0, Int.cast_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrange]
  let eW : W ≃ₗ[K] ({ p : Fin n × Fin n // p.1 < p.2 } → K) :=
    { toFun := fun f z => f.1 ⟨{Sum.inr z}, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_singleton _⟩⟩
      invFun := fun g => ⟨fun S => ∑ z : { p : Fin n × Fin n // p.1 < p.2 },
          if S.1 = {Sum.inr z} then g z else 0,
        fun S i hS => Finset.sum_eq_zero fun z _ => by
          rw [if_neg]; intro h; rw [hS] at h
          have : (Sum.inl i : FreeNilp2Idx n) ∈ ({Sum.inr z} : Finset _) := by
            rw [← h]; exact Finset.mem_singleton_self _
          simp at this⟩
      left_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext; funext S
        rcases Finset.card_eq_one.mp (Finset.mem_powersetCard.mp S.2).2 with ⟨a, ha⟩
        cases a with
        | inl i =>
          dsimp only
          rw [hf S i ha]
          refine Finset.sum_eq_zero fun z _ => ?_
          rw [if_neg]; intro h; rw [ha] at h
          have : (Sum.inl i : FreeNilp2Idx n) ∈ ({Sum.inr z} : Finset _) := by
            rw [← h]; exact Finset.mem_singleton_self _
          simp at this
        | inr z =>
          dsimp only
          rw [Finset.sum_eq_single z]
          · simp only [ha, ↓reduceIte]; congr 1; exact Subtype.ext ha.symm
          · intro w _ hwz
            rw [if_neg]; intro h; rw [ha] at h
            have : (Sum.inr z : FreeNilp2Idx n) ∈ ({Sum.inr w} : Finset _) := by
              rw [← h]; exact Finset.mem_singleton_self _
            exact hwz (Sum.inr.inj (Finset.mem_singleton.mp this)).symm
          · intro h; exact absurd (Finset.mem_univ z) h
      right_inv := fun g => funext fun z => by
        dsimp only
        rw [Finset.sum_eq_single z]
        · simp
        · intro w _ hwz
          rw [if_neg]; intro h
          have : (Sum.inr z : FreeNilp2Idx n) ∈ ({Sum.inr w} : Finset _) := by
            rw [← h]; exact Finset.mem_singleton_self _
          exact hwz (Sum.inr.inj (Finset.mem_singleton.mp this)).symm
        · intro h; exact absurd (Finset.mem_univ z) h
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [LinearEquiv.finrank_eq eW, finrank_pi_card, card_lt_pairs]

private lemma finrank_ceHomology_one (K : Type) [Field K] (n : ℕ) :
    Module.finrank K (ceHomology K n 1) = n := by
  have h := finrank_ceHomology_eq K n 1
  have h0 : Module.finrank K (ceBoundaryFrom K n 1).range = 0 := by
    change Module.finrank K (ceBoundary K n 0).range = 0
    rw [ceBoundary_zero_eq_zero]; exact finrank_range_zero_eq
  have h1 := finrank_ceBoundary_one K n
  rw [h0, h1] at h
  have hc : Fintype.card (CEBasis n 1) = n + n.choose 2 := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, card_freeNilp2Idx,
      Nat.choose_one_right]
  omega

private lemma finrank_ceBoundary_two (K : Type) [Field K] (n : ℕ) :
    Module.finrank K (ceBoundary K n 2).range = (n.choose 2).choose 2 + n.choose 3 := by
  -- Subspaces of CEChain K n 2: VW-supported and WW-supported
  let P_VW : Submodule K (CEChain K n 2) :=
    { carrier := { f | ∀ S : CEBasis n 2, (∃ i : Fin n, ∃ z, S.1 = {Sum.inl i, Sum.inr z}) ∨ f S = 0 }
      add_mem' := fun ha hb S => by
        rcases ha S with h | h1
        · exact Or.inl h
        · rcases hb S with h | h2
          · exact Or.inl h
          · exact Or.inr (by simp [h1, h2])
      zero_mem' := fun _ => Or.inr rfl
      smul_mem' := fun c _ ha S => by
        rcases ha S with h | h1
        · exact Or.inl h
        · exact Or.inr (by simp [h1]) }
  let P_WW : Submodule K (CEChain K n 2) :=
    { carrier := { f | ∀ S : CEBasis n 2, (∃ z₁ z₂, S.1 = {Sum.inr z₁, Sum.inr z₂}) ∨ f S = 0 }
      add_mem' := fun ha hb S => by
        rcases ha S with h | h1
        · exact Or.inl h
        · rcases hb S with h | h2
          · exact Or.inl h
          · exact Or.inr (by simp [h1, h2])
      zero_mem' := fun _ => Or.inr rfl
      smul_mem' := fun c _ ha S => by
        rcases ha S with h | h1
        · exact Or.inl h
        · exact Or.inr (by simp [h1]) }
  let R := (ceBoundary K n 2).range
  let R_VW : Submodule K (CEChain K n 2) := R ⊓ P_VW
  let R_WW : Submodule K (CEChain K n 2) := R ⊓ P_WW
  -- First: P_VW ⊓ P_WW = ⊥
  have hdisjP : P_VW ⊓ P_WW = ⊥ := by
    rw [eq_bot_iff]
    rintro f ⟨hf1, hf2⟩
    funext S
    rcases hf1 S with ⟨i, z, hS1⟩ | h0
    · rcases hf2 S with ⟨z₁, z₂, hS2⟩ | h0
      · exfalso
        have hm : (Sum.inl i : FreeNilp2Idx n) ∈ ({Sum.inr z₁, Sum.inr z₂} : Finset _) := by
          rw [← hS2, hS1]; exact Finset.mem_insert_self _ _
        simp at hm
      · exact h0
    · exact h0
  -- Second: R = R_VW ⊔ R_WW (split preimage x into VVV part and non-VVV part)
  let isVVV : CEBasis n 3 → Prop := fun T => ∀ a ∈ T.1, ∃ i : Fin n, a = Sum.inl i
  classical
  have hR_split : R = R_VW ⊔ R_WW := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      let x1 : CEChain K n 3 := fun T => if isVVV T then x T else 0
      let x2 : CEChain K n 3 := fun T => if isVVV T then 0 else x T
      have hx : x = x1 + x2 := funext fun T => by
        simp only [x1, x2, Pi.add_apply]; split_ifs <;> simp
      rw [hx, map_add]
      refine Submodule.add_mem_sup ⟨⟨x1, rfl⟩, fun S => ?_⟩ ⟨⟨x2, rfl⟩, fun S => ?_⟩
      · by_cases hVW : ∃ i : Fin n, ∃ z, S.1 = {Sum.inl i, Sum.inr z}
        · exact Or.inl hVW
        · right
          simp only [ceBoundary, LinearMap.coe_mk, AddHom.coe_mk]
          refine Finset.sum_eq_zero fun T _ => ?_
          by_cases hT : isVVV T
          · have h0 : ceMatrixEntry n 2 S T = 0 := by
              by_contra hne
              rcases (ceMatrixEntry_ne_zero_iff n 2 S T).mp hne with ⟨z, h1, h2, _, hSz⟩
              have hcardT : T.1.card = 3 := (Finset.mem_powersetCard.mp T.2).2
              have hne12 : (Sum.inl z.1.1 : FreeNilp2Idx n) ≠ Sum.inl z.1.2 :=
                fun h => ne_of_lt z.2 (Sum.inl.inj h)
              have hcard_er : ((T.1.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2)).card = 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne12.symm, h2⟩),
                  Finset.card_erase_of_mem h1, hcardT]
              rcases Finset.card_eq_one.mp hcard_er with ⟨a, ha⟩
              have haT : a ∈ T.1 := by
                have : a ∈ (T.1.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2) := by rw [ha]; simp
                exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase this)
              rcases hT a haT with ⟨i, rfl⟩
              apply hVW
              refine ⟨i, z, ?_⟩
              rw [hSz, ha, Finset.pair_comm]
            rw [h0, Int.cast_zero, zero_mul]
          · simp [x1, hT]
      · by_cases hWW : ∃ z₁ z₂, S.1 = {Sum.inr z₁, Sum.inr z₂}
        · exact Or.inl hWW
        · right
          simp only [ceBoundary, LinearMap.coe_mk, AddHom.coe_mk]
          refine Finset.sum_eq_zero fun T _ => ?_
          by_cases hT : isVVV T
          · simp [x2, hT]
          · have h0 : ceMatrixEntry n 2 S T = 0 := by
              by_contra hne
              rcases (ceMatrixEntry_ne_zero_iff n 2 S T).mp hne with ⟨z, h1, h2, _, hSz⟩
              have hcardT : T.1.card = 3 := (Finset.mem_powersetCard.mp T.2).2
              have hne12 : (Sum.inl z.1.1 : FreeNilp2Idx n) ≠ Sum.inl z.1.2 :=
                fun h => ne_of_lt z.2 (Sum.inl.inj h)
              have hcard_er : ((T.1.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2)).card = 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne12.symm, h2⟩),
                  Finset.card_erase_of_mem h1, hcardT]
              rcases Finset.card_eq_one.mp hcard_er with ⟨a, ha⟩
              cases a with
              | inl i =>
                apply hT
                intro b hb
                by_cases hb1 : b = Sum.inl z.1.1
                · exact ⟨z.1.1, hb1⟩
                · by_cases hb2 : b = Sum.inl z.1.2
                  · exact ⟨z.1.2, hb2⟩
                  · have : b ∈ (T.1.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2) :=
                      Finset.mem_erase.mpr ⟨hb2, Finset.mem_erase.mpr ⟨hb1, hb⟩⟩
                    rw [ha, Finset.mem_singleton] at this
                    exact ⟨i, this⟩
              | inr z₂ =>
                apply hWW
                refine ⟨z, z₂, ?_⟩
                rw [hSz, ha]
            rw [h0, Int.cast_zero, zero_mul]
    · exact sup_le inf_le_left inf_le_left
  -- Third: R_WW = P_WW, and finrank P_WW = C(C(n, 2), 2)
  have hR_WW : R_WW = P_WW := by
    apply le_antisymm inf_le_right
    intro f hf
    refine ⟨?_, hf⟩
    -- Build preimage in CEChain K n 3 for f ∈ P_WW
    let wwSub := { s : Finset { p : Fin n × Fin n // p.1 < p.2 } //
      s ∈ (Finset.univ : Finset { p : Fin n × Fin n // p.1 < p.2 }).powersetCard 2 }
    -- For each S with S.1 = {inr z1, inr z2}, pick T = {inl z1.1.1, inl z1.1.2, inr z2}
    have hbasis_mem : ∀ z₁ z₂ : { p : Fin n × Fin n // p.1 < p.2 }, z₁ ≠ z₂ →
        (fun S : CEBasis n 2 => if S.1 = {Sum.inr z₁, Sum.inr z₂} then (1 : K) else 0) ∈ R := by
      intro z₁ z₂ hne12
      let T : CEBasis n 3 := ⟨{Sum.inl z₁.1.1, Sum.inl z₁.1.2, Sum.inr z₂},
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp
          · simp [ne_of_lt z₁.2]⟩⟩
      let S₀ : CEBasis n 2 := ⟨{Sum.inr z₁, Sum.inr z₂},
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          Finset.card_pair (fun h => hne12 (Sum.inr.inj h))⟩⟩
      have hstep : ceMatrixEntry n 2 S₀ T =
          (-1 : ℤ) ^ (elemPos n T.1 (Sum.inl z₁.1.1) + elemPos n T.1 (Sum.inl z₁.1.2) +
            elemPos n ((T.1.erase (Sum.inl z₁.1.1)).erase (Sum.inl z₁.1.2)) (Sum.inr z₁)) := by
        apply ceMatrixEntry_eq_single
        · simp [T]
        · simp [T]
        · simp [T, hne12]
        · ext x; simp only [S₀, T, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
          constructor
          · rintro (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr ⟨by simp, by simp, Or.inr (Or.inr rfl)⟩
          · rintro (rfl | ⟨hx2, hx1, rfl | rfl | rfl⟩)
            · exact Or.inl rfl
            · exact absurd rfl hx1
            · exact absurd rfl hx2
            · exact Or.inr rfl
      have hsq : (ceMatrixEntry n 2 S₀ T : K) * (ceMatrixEntry n 2 S₀ T : K) = 1 := by
        rw [hstep, ← Int.cast_mul, ← pow_add, ← two_mul, pow_mul]; norm_num
      refine ⟨fun U => if U = T then (ceMatrixEntry n 2 S₀ T : K) else 0, funext fun S => ?_⟩
      simp only [ceBoundary, LinearMap.coe_mk, AddHom.coe_mk, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hS : S.1 = {Sum.inr z₁, Sum.inr z₂}
      · have hSe : S = S₀ := Subtype.ext hS
        rw [if_pos hS, hSe, hsq]
      · rw [if_neg hS]
        have h0 : ceMatrixEntry n 2 S T = 0 := by
          by_contra hne
          rcases (ceMatrixEntry_ne_zero_iff n 2 S T).mp hne with ⟨w, h1, h2, _, hSw⟩
          have hw1 : w.1.1 = z₁.1.1 ∨ w.1.1 = z₁.1.2 := by
            simp only [T, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq,
              or_false] at h1
            exact h1
          have hw2 : w.1.2 = z₁.1.1 ∨ w.1.2 = z₁.1.2 := by
            simp only [T, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq,
              or_false] at h2
            exact h2
          have hwz : w = z₁ := by
            rcases hw1 with h1' | h1' <;> rcases hw2 with h2' | h2'
            · exact absurd (h1'.trans h2'.symm) (ne_of_lt w.2)
            · exact Subtype.ext (Prod.ext h1' h2')
            · exact absurd (h1' ▸ h2' ▸ w.2) (not_lt.mpr (le_of_lt z₁.2))
            · exact absurd (h1'.trans h2'.symm) (ne_of_lt w.2)
          subst hwz
          apply hS
          rw [hSw]
          ext x; simp only [T, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hx2, hx1, rfl | rfl | rfl⟩)
            · exact Or.inl rfl
            · exact absurd rfl hx1
            · exact absurd rfl hx2
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr ⟨by simp, by simp, Or.inr (Or.inr rfl)⟩
        rw [h0, Int.cast_zero, zero_mul]
    have hf_sum : f = ∑ S : CEBasis n 2, f S • (fun U : CEBasis n 2 => if U = S then (1 : K) else 0) := by
      funext U; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hf_sum]
    refine Submodule.sum_mem R fun S _ => ?_
    rcases hf S with ⟨z₁, z₂, hS⟩ | h0
    · by_cases hne : z₁ = z₂
      · exfalso
        have hc : S.1.card = 2 := (Finset.mem_powersetCard.mp S.2).2
        rw [hS, hne] at hc; simp at hc
      · have hmem := hbasis_mem z₁ z₂ hne
        have heq : (fun U : CEBasis n 2 => if U = S then (1 : K) else 0) =
            (fun U : CEBasis n 2 => if U.1 = {Sum.inr z₁, Sum.inr z₂} then (1 : K) else 0) :=
          funext fun U => by simp [Subtype.ext_iff, hS]
        rw [heq]
        exact R.smul_mem (f S) hmem
    · rw [h0, zero_smul]; exact R.zero_mem
  have hfr_WW : Module.finrank K R_WW = (n.choose 2).choose 2 := by
    rw [hR_WW]
    let WWIdx := { s : Finset { p : Fin n × Fin n // p.1 < p.2 } //
      s ∈ (Finset.univ : Finset { p : Fin n × Fin n // p.1 < p.2 }).powersetCard 2 }
    let liftWW : WWIdx → CEBasis n 2 := fun s =>
      ⟨s.1.image Sum.inr, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_image_of_injective _ Sum.inr_injective,
          (Finset.mem_powersetCard.mp s.2).2]⟩⟩
    have hlift_inj : Function.Injective liftWW := by
      intro s₁ s₂ h
      apply Subtype.ext; ext z
      have := Finset.ext_iff.mp (congrArg Subtype.val h) (Sum.inr z)
      simpa only [liftWW, Finset.mem_image, Sum.inr.injEq, exists_eq_right] using this
    let eWW : P_WW ≃ₗ[K] (WWIdx → K) :=
      { toFun := fun f s => f.1 (liftWW s)
        invFun := fun g => ⟨fun S => ∑ s : WWIdx, if liftWW s = S then g s else 0,
          fun S => by
            by_cases hS : ∃ s : WWIdx, liftWW s = S
            · rcases hS with ⟨s, hs⟩
              rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp s.2).2 with ⟨z₁, z₂, _, hs2⟩
              exact Or.inl ⟨z₁, z₂, by rw [← hs]; simp [liftWW, hs2]⟩
            · right; refine Finset.sum_eq_zero fun s _ => ?_
              rw [if_neg (fun h => hS ⟨s, h⟩)]⟩
        left_inv := fun ⟨f, hf⟩ => by
          apply Subtype.ext; funext S
          rcases hf S with ⟨z₁, z₂, hS⟩ | h0
          · have hne : z₁ ≠ z₂ := by
              intro h; have hc := (Finset.mem_powersetCard.mp S.2).2
              rw [hS, h] at hc; simp at hc
            let s₀ : WWIdx := ⟨{z₁, z₂}, Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ _, Finset.card_pair hne⟩⟩
            have hs0 : liftWW s₀ = S := Subtype.ext (by simp [liftWW, s₀, hS])
            dsimp only
            rw [Finset.sum_eq_single s₀]
            · simp [hs0]
            · intro s _ hss; rw [if_neg (fun h => hss (hlift_inj (h.trans hs0.symm)))]
            · intro h; exact absurd (Finset.mem_univ s₀) h
          · dsimp only
            rw [h0]
            refine Finset.sum_eq_zero fun s _ => ?_
            split_ifs with hs
            · rw [hs, h0]
            · rfl
        right_inv := fun g => funext fun s => by
          dsimp only
          rw [Finset.sum_eq_single s]
          · simp
          · intro t _ hts; rw [if_neg (fun h => hts (hlift_inj h))]
          · intro h; exact absurd (Finset.mem_univ s) h
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [LinearEquiv.finrank_eq eWW, finrank_pi_card, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, card_lt_pairs]
  -- Fourth: finrank R_VW = C(n, 3) via bijection with 3-element subsets of Fin n
  let VVVIdx := { s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 }
  let liftVVV : VVVIdx → CEBasis n 3 := fun s =>
    ⟨s.1.image Sum.inl, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ Sum.inl_injective,
        (Finset.mem_powersetCard.mp s.2).2]⟩⟩
  have hliftVVV_inj : Function.Injective liftVVV := by
    intro s₁ s₂ h
    apply Subtype.ext; ext i
    have := Finset.ext_iff.mp (congrArg Subtype.val h) (Sum.inl i)
    simpa only [liftVVV, Finset.mem_image, Sum.inl.injEq, exists_eq_right] using this
  let φ : (VVVIdx → K) →ₗ[K] CEChain K n 2 :=
    { toFun := fun c => ceBoundary K n 2 (fun T => ∑ s : VVVIdx, if liftVVV s = T then c s else 0)
      map_add' := fun c₁ c₂ => by
        rw [← map_add]; congr 1; funext T
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
      map_smul' := fun a c => by
        rw [← map_smul]; congr 1; funext T
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp }
  have hφ_range : φ.range = R_VW := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      refine ⟨⟨_, rfl⟩, fun S => ?_⟩
      by_cases hVW : ∃ i : Fin n, ∃ z, S.1 = {Sum.inl i, Sum.inr z}
      · exact Or.inl hVW
      · right
        simp only [φ, ceBoundary, LinearMap.coe_mk, AddHom.coe_mk]
        refine Finset.sum_eq_zero fun T _ => ?_
        by_cases hT : ∃ s : VVVIdx, liftVVV s = T
        · rcases hT with ⟨s, rfl⟩
          have h0 : ceMatrixEntry n 2 S (liftVVV s) = 0 := by
            by_contra hne
            rcases (ceMatrixEntry_ne_zero_iff n 2 S (liftVVV s)).mp hne with ⟨z, h1, h2, _, hSz⟩
            have hcardT : (liftVVV s).1.card = 3 := (Finset.mem_powersetCard.mp (liftVVV s).2).2
            have hne12 : (Sum.inl z.1.1 : FreeNilp2Idx n) ≠ Sum.inl z.1.2 :=
              fun h => ne_of_lt z.2 (Sum.inl.inj h)
            have hcard_er : (((liftVVV s).1.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2)).card = 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne12.symm, h2⟩),
                Finset.card_erase_of_mem h1, hcardT]
            rcases Finset.card_eq_one.mp hcard_er with ⟨a, ha⟩
            have haT : a ∈ (liftVVV s).1 := by
              have : a ∈ ((liftVVV s).1.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2) := by rw [ha]; simp
              exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase this)
            rcases Finset.mem_image.mp haT with ⟨i, _, rfl⟩
            exact hVW ⟨i, z, by rw [hSz, ha, Finset.pair_comm]⟩
          rw [h0, Int.cast_zero, zero_mul]
        · have hsum0 : (∑ s : VVVIdx, if liftVVV s = T then c s else 0) = 0 :=
            Finset.sum_eq_zero fun s _ => if_neg (fun h => hT ⟨s, h⟩)
          rw [hsum0, mul_zero]
    · rintro f ⟨⟨x, rfl⟩, hfVW⟩
      refine ⟨fun s => x (liftVVV s), ?_⟩
      -- Difference ceBoundary x - φ (x ∘ liftVVV) lies in P_WW ⊓ P_VW = ⊥
      have hdiff_VW : ceBoundary K n 2 x - φ (fun s => x (liftVVV s)) ∈ P_VW := by
        have hφ_in : φ (fun s => x (liftVVV s)) ∈ P_VW := by
          intro S
          by_cases hVW : ∃ i : Fin n, ∃ z, S.1 = {Sum.inl i, Sum.inr z}
          · exact Or.inl hVW
          · right
            simp only [φ, ceBoundary, LinearMap.coe_mk, AddHom.coe_mk]
            refine Finset.sum_eq_zero fun T _ => ?_
            by_cases hT : ∃ s : VVVIdx, liftVVV s = T
            · rcases hT with ⟨s, rfl⟩
              have h0 : ceMatrixEntry n 2 S (liftVVV s) = 0 := by
                by_contra hne
                rcases (ceMatrixEntry_ne_zero_iff n 2 S (liftVVV s)).mp hne with ⟨z, h1, h2, _, hSz⟩
                have hcardT : (liftVVV s).1.card = 3 := (Finset.mem_powersetCard.mp (liftVVV s).2).2
                have hne12 : (Sum.inl z.1.1 : FreeNilp2Idx n) ≠ Sum.inl z.1.2 :=
                  fun h => ne_of_lt z.2 (Sum.inl.inj h)
                have hcard_er : (((liftVVV s).1.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2)).card = 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne12.symm, h2⟩),
                    Finset.card_erase_of_mem h1, hcardT]
                rcases Finset.card_eq_one.mp hcard_er with ⟨a, ha⟩
                have haT : a ∈ (liftVVV s).1 := by
                  have : a ∈ ((liftVVV s).1.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2) := by rw [ha]; simp
                  exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase this)
                rcases Finset.mem_image.mp haT with ⟨i, _, rfl⟩
                exact hVW ⟨i, z, by rw [hSz, ha, Finset.pair_comm]⟩
              rw [h0, Int.cast_zero, zero_mul]
            · have hsum0 : (∑ s : VVVIdx, if liftVVV s = T then x (liftVVV s) else 0) = 0 :=
                Finset.sum_eq_zero fun s _ => if_neg (fun h => hT ⟨s, h⟩)
              rw [hsum0, mul_zero]
        exact P_VW.sub_mem hfVW hφ_in
      have hdiff_WW : ceBoundary K n 2 x - φ (fun s => x (liftVVV s)) ∈ P_WW := by
        intro S
        by_cases hWW : ∃ z₁ z₂, S.1 = {Sum.inr z₁, Sum.inr z₂}
        · exact Or.inl hWW
        · right
          simp only [φ, ceBoundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
            ← Finset.sum_sub_distrib, ← mul_sub]
          refine Finset.sum_eq_zero fun T _ => ?_
          by_cases hT : ∃ s : VVVIdx, liftVVV s = T
          · rcases hT with ⟨s, rfl⟩
            have hsum : (∑ t : VVVIdx, if liftVVV t = liftVVV s then x (liftVVV t) else 0) =
                x (liftVVV s) := by
              rw [Finset.sum_eq_single s]
              · simp
              · intro t _ hts; rw [if_neg (fun h => hts (hliftVVV_inj h))]
              · intro h; exact absurd (Finset.mem_univ s) h
            rw [hsum, sub_self, mul_zero]
          · have h0 : ceMatrixEntry n 2 S T = 0 := by
              by_contra hne
              rcases (ceMatrixEntry_ne_zero_iff n 2 S T).mp hne with ⟨z, h1, h2, _, hSz⟩
              have hcardT : T.1.card = 3 := (Finset.mem_powersetCard.mp T.2).2
              have hne12 : (Sum.inl z.1.1 : FreeNilp2Idx n) ≠ Sum.inl z.1.2 :=
                fun h => ne_of_lt z.2 (Sum.inl.inj h)
              have hcard_er : ((T.1.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2)).card = 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne12.symm, h2⟩),
                  Finset.card_erase_of_mem h1, hcardT]
              rcases Finset.card_eq_one.mp hcard_er with ⟨a, ha⟩
              cases a with
              | inl i =>
                have hTi : T.1 = ({z.1.1, z.1.2, i} : Finset (Fin n)).image Sum.inl := by
                  ext b; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · intro hb
                    by_cases hb1 : b = Sum.inl z.1.1
                    · exact ⟨z.1.1, Or.inl rfl, hb1.symm⟩
                    · by_cases hb2 : b = Sum.inl z.1.2
                      · exact ⟨z.1.2, Or.inr (Or.inl rfl), hb2.symm⟩
                      · have : b ∈ (T.1.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2) :=
                          Finset.mem_erase.mpr ⟨hb2, Finset.mem_erase.mpr ⟨hb1, hb⟩⟩
                        rw [ha, Finset.mem_singleton] at this
                        exact ⟨i, Or.inr (Or.inr rfl), this.symm⟩
                  · rintro ⟨k, hk, rfl⟩
                    rcases hk with rfl | rfl | rfl
                    · exact h1
                    · exact h2
                    · have : (Sum.inl k : FreeNilp2Idx n) ∈ (T.1.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2) := by
                        rw [ha]; simp
                      exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase this)
                have hcard3 : ({z.1.1, z.1.2, i} : Finset (Fin n)).card = 3 := by
                  have := congrArg Finset.card hTi
                  rw [hcardT, Finset.card_image_of_injective _ Sum.inl_injective] at this
                  exact this.symm
                exact hT ⟨⟨{z.1.1, z.1.2, i}, Finset.mem_powersetCard.mpr
                  ⟨Finset.subset_univ _, hcard3⟩⟩, Subtype.ext hTi.symm⟩
              | inr z₂ => exact hWW ⟨z, z₂, by rw [hSz, ha]⟩
            rw [h0, Int.cast_zero, zero_mul]
      have h0 : ceBoundary K n 2 x - φ (fun s => x (liftVVV s)) = 0 := by
        have hm : ceBoundary K n 2 x - φ (fun s => x (liftVVV s)) ∈ (P_VW ⊓ P_WW : Submodule K _) :=
          ⟨hdiff_VW, hdiff_WW⟩
        rw [hdisjP] at hm; exact hm
      exact (sub_eq_zero.mp h0).symm
  -- Prove φ is injective!
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    funext s
    have hcard3 : s.1.card = 3 := (Finset.mem_powersetCard.mp s.2).2
    have hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
    let a := s.1.min' hne
    have ha : a ∈ s.1 := Finset.min'_mem s.1 hne
    have hcard2 : (s.1.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, hcard3]
    have hne2 : (s.1.erase a).Nonempty := Finset.card_pos.mp (by omega)
    let b := (s.1.erase a).min' hne2
    let d := (s.1.erase a).max' hne2
    have hb : b ∈ s.1.erase a := Finset.min'_mem _ hne2
    have hd : d ∈ s.1.erase a := Finset.max'_mem _ hne2
    have hab : a < b := lt_of_le_of_ne (Finset.min'_le s.1 b (Finset.mem_of_mem_erase hb))
      (Finset.mem_erase.mp hb).1.symm
    have hbd : b < d := by
      rcases lt_or_eq_of_le (Finset.min'_le _ d hd) with hlt | heq
      · exact hlt
      · exfalso
        have hsub : s.1.erase a ⊆ {b} := fun x hx => by
          have h1 := Finset.min'_le _ x hx
          have h2 := Finset.le_max' _ x hx
          have hxb : x = b := le_antisymm (by change x ≤ (s.1.erase a).min' hne2; rw [heq]; exact h2) h1
          simp [hxb]
        have := Finset.card_le_card hsub; simp at this; omega
    have hs_eq : s.1 = {a, b, d} := by
      have hsub : ({a, b, d} : Finset (Fin n)) ⊆ s.1 := by
        intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
        · exact ha
        · exact Finset.mem_of_mem_erase hb
        · exact Finset.mem_of_mem_erase hd
      exact (Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton, hcard3]
        · simp [ne_of_lt hbd]
        · simp [ne_of_lt hab, ne_of_lt (lt_trans hab hbd)])).symm
    let z : { p : Fin n × Fin n // p.1 < p.2 } := ⟨(b, d), hbd⟩
    let S₀ : CEBasis n 2 := ⟨{Sum.inl a, Sum.inr z}, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, Finset.card_pair (by simp)⟩⟩
    have hval := congrFun hc S₀
    simp only [φ, ceBoundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hval
    rw [Finset.sum_eq_single (liftVVV s)] at hval
    · have hsum_s : (∑ t : VVVIdx, if liftVVV t = liftVVV s then c t else 0) = c s := by
        rw [Finset.sum_eq_single s]
        · simp
        · intro t _ hts; rw [if_neg (fun h => hts (hliftVVV_inj h))]
        · intro h; exact absurd (Finset.mem_univ s) h
      rw [hsum_s] at hval
      have hentry_ne : (ceMatrixEntry n 2 S₀ (liftVVV s) : K) ≠ 0 := by
        have hstep : ceMatrixEntry n 2 S₀ (liftVVV s) =
            (-1 : ℤ) ^ (elemPos n (liftVVV s).1 (Sum.inl b) + elemPos n (liftVVV s).1 (Sum.inl d) +
              elemPos n (((liftVVV s).1.erase (Sum.inl b)).erase (Sum.inl d)) (Sum.inr z)) := by
          apply ceMatrixEntry_eq_single n 2 S₀ (liftVVV s) z
          · exact Finset.mem_image.mpr ⟨b, Finset.mem_of_mem_erase hb, rfl⟩
          · exact Finset.mem_image.mpr ⟨d, Finset.mem_of_mem_erase hd, rfl⟩
          · simp [liftVVV]
          · ext x; simp only [S₀, liftVVV, hs_eq, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_erase, Finset.mem_image]
            constructor
            · rintro (rfl | rfl)
              · exact Or.inr ⟨fun h => ne_of_lt (lt_trans hab hbd) (Sum.inl.inj h),
                  fun h => ne_of_lt hab (Sum.inl.inj h), ⟨a, Or.inl rfl, rfl⟩⟩
              · exact Or.inl rfl
            · rintro (rfl | ⟨hxd, hxb, ⟨k, rfl | rfl | rfl, rfl⟩⟩)
              · exact Or.inr rfl
              · exact Or.inl rfl
              · exact absurd rfl hxb
              · exact absurd rfl hxd
        rw [hstep, Int.cast_pow, Int.cast_neg, Int.cast_one]
        exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      exact (mul_eq_zero.mp hval).resolve_left hentry_ne
    · intro T _ hTs
      by_cases hT : ∃ t : VVVIdx, liftVVV t = T
      · rcases hT with ⟨t, rfl⟩
        have h0 : ceMatrixEntry n 2 S₀ (liftVVV t) = 0 := by
          by_contra hne
          rcases (ceMatrixEntry_ne_zero_iff n 2 S₀ (liftVVV t)).mp hne with ⟨w, h1, h2, _, hSw⟩
          have hwz : w = z := by
            have hm : Sum.inr w ∈ S₀.1 := by rw [hSw]; exact Finset.mem_insert_self _ _
            simp only [S₀, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq,
              false_or] at hm
            exact hm
          subst hwz
          have ha_in : Sum.inl a ∈ (liftVVV t).1 := by
            have hm : Sum.inl a ∈ S₀.1 := Finset.mem_insert_self _ _
            rw [hSw] at hm
            rcases Finset.mem_insert.mp hm with h | h
            · exact absurd h (by simp)
            · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
          have hsub : (liftVVV s).1 ⊆ (liftVVV t).1 := by
            intro x hx
            simp only [liftVVV, hs_eq, Finset.mem_image, Finset.mem_insert,
              Finset.mem_singleton] at hx
            rcases hx with ⟨k, rfl | rfl | rfl, rfl⟩
            · exact ha_in
            · exact h1
            · exact h2
          have heq : liftVVV t = liftVVV s := Subtype.ext (Finset.eq_of_subset_of_card_le hsub
            (by rw [(Finset.mem_powersetCard.mp (liftVVV s).2).2,
              (Finset.mem_powersetCard.mp (liftVVV t).2).2])).symm
          exact hTs heq
        rw [h0, Int.cast_zero, zero_mul]
      · have hsum0 : (∑ t : VVVIdx, if liftVVV t = T then c t else 0) = 0 :=
          Finset.sum_eq_zero fun t _ => if_neg (fun h => hT ⟨t, h⟩)
        rw [hsum0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hfr_VW : Module.finrank K R_VW = n.choose 3 := by
    rw [← hφ_range]
    have hker : φ.ker = ⊥ := LinearMap.ker_eq_bot.mpr hφ_inj
    have hrk := finrank_range_add_finrank_ker φ
    rw [finrank_eq_zero_of_eq_bot hker, add_zero, finrank_pi_card, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hrk
    exact hrk
  have hdisjR : R_VW ⊓ R_WW = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨hx1, hx2⟩
    have : x ∈ (P_VW ⊓ P_WW : Submodule K _) := ⟨hx1.2, hx2.2⟩
    rw [hdisjP] at this; exact this
  have hsup := finrank_sup_add_finrank_inf R_VW R_WW
  rw [← hR_split, finrank_eq_zero_of_eq_bot hdisjR, add_zero, hfr_VW, hfr_WW] at hsup
  change Module.finrank K R = _
  omega

private lemma choose2_add (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + a * b + b.choose 2 := by
  have h2 : ∀ k : ℕ, 2 * k.choose 2 = k * (k - 1) := by
    intro k; rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  have h1 := h2 (a + b)
  have h2a := h2 a
  have h2b := h2 b
  cases a with
  | zero => simp
  | succ a =>
    cases b with
    | zero => simp
    | succ b =>
      have h1' : 2 * (a + 1 + (b + 1)).choose 2 = (a + 1 + (b + 1)) * (a + b + 1) := by
        convert h1 using 2; omega
      simp only [Nat.add_sub_cancel] at h2a h2b
      nlinarith

private lemma three_mul_h2_formula (n : ℕ) :
    3 * (n * n.choose 2 - n.choose 3) = n * (n * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have h2s : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have h3s : (n + 1).choose 3 = n.choose 3 + n.choose 2 := by
      rw [Nat.choose_succ_succ, add_comm]
    have hle : n.choose 3 ≤ n * n.choose 2 := by
      cases n with
      | zero => simp
      | succ m =>
        have h6 : 6 * (m + 1).choose 3 = (m + 1) * m * (m - 1) := by
          clear ih h2 h2s h3s
          induction m with
          | zero => decide
          | succ k ihk =>
            rw [Nat.choose_succ_succ]
            have hk2 : 2 * (k + 1).choose 2 = (k + 1) * k := by
              rw [Nat.choose_two_right]; simp only [Nat.add_sub_cancel]
              exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd
            cases k with
            | zero => decide
            | succ j =>
              simp only [Nat.add_sub_cancel] at ihk ⊢
              nlinarith
        have h2m : 2 * (m + 1).choose 2 = (m + 1) * m := by
          rw [Nat.choose_two_right]; simp only [Nat.add_sub_cancel]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd
        have hm1 : m - 1 ≤ m := Nat.sub_le m 1
        nlinarith
    have hles : (n + 1).choose 3 ≤ (n + 1) * (n + 1).choose 2 := by
      rw [h3s, h2s]; nlinarith
    rw [h2s, h3s]
    cases n with
    | zero => simp
    | succ m =>
      have hm2 : 2 * (m + 1).choose 2 = (m + 1) * m := by
        rw [Nat.choose_two_right]; simp only [Nat.add_sub_cancel]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd
      have hge1 : 1 ≤ (m + 1) * (m + 1) := by nlinarith
      have hge2 : 1 ≤ (m + 2) * (m + 2) := by nlinarith
      have hles' : (m + 1).choose 3 + (m + 1).choose 2 ≤
          (m + 1 + 1) * ((m + 1).choose 2 + (m + 1)) := by
        rw [← h2s, ← h3s]; exact hles
      zify [hle, hles', hge1, hge2] at ih ⊢
      have hm2z : (2 : ℤ) * ((m + 1).choose 2 : ℤ) = ((m : ℤ) + 1) * (m : ℤ) := by exact_mod_cast hm2
      nlinarith

private lemma finrank_ceHomology_two (K : Type) [Field K] (n : ℕ) :
    3 * Module.finrank K (ceHomology K n 2) = n * (n * n - 1) := by
  have h := finrank_ceHomology_eq K n 2
  have hb1 : Module.finrank K (ceBoundaryFrom K n 2).range = n.choose 2 :=
    finrank_ceBoundary_one K n
  have hb2 := finrank_ceBoundary_two K n
  rw [hb1, hb2] at h
  have hc : Fintype.card (CEBasis n 2) = (n + n.choose 2).choose 2 := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, card_freeNilp2Idx]
  rw [hc, choose2_add] at h
  have hsub : Module.finrank K (ceHomology K n 2) = n * n.choose 2 - n.choose 3 := by omega
  rw [hsub]
  exact three_mul_h2_formula n

/-! ### Part 6: Main Theorem -/

theorem solution :
    ∀ (K : Type) [Field K] (n : ℕ),
      IsTwoStepNilpotentLie K (bracket2 K n) ∧
      Module.finrank K (FreeNilp2 K n) = n + n.choose 2 ∧
      (∀ (L : Type) [AddCommGroup L] [Module K L] (br : L → L → L),
        IsTwoStepNilpotentLie K br → ∀ (f : Fin n → L),
        ∃! (Φ : FreeNilp2 K n →ₗ[K] L),
          (∀ x y, Φ (bracket2 K n x y) = br (Φ x) (Φ y)) ∧
          (∀ i : Fin n, Φ (freeNilp2Gen K n i) = f i)) ∧
      (∀ p, ceBoundaries K n p ≤ ceCycles K n p) ∧
      (∀ p, ceCoboundaries K n p ≤ ceCocycles K n p) ∧
      (∀ p, Module.finrank K (ceHomology K n p) = Module.finrank K (ceCohomology K n p)) ∧
      (∀ p, p ≤ n + n.choose 2 →
        Module.finrank K (ceHomology K n p) =
        Module.finrank K (ceHomology K n (n + n.choose 2 - p))) ∧
      (1 ≤ n →
        ∑ p ∈ Finset.range (n + n.choose 2 + 1),
          (-1 : ℤ) ^ p * (Module.finrank K (ceHomology K n p) : ℤ) = 0) ∧
      (∀ (σ : K →+* K), (∀ x, σ (σ x) = x) →
        (∀ (m : ℕ) (v : Fin m → K), (∑ i, σ (v i) * v i) = 0 → v = 0) →
        ∀ p,
          LinearMap.ker (ceLaplacian K n p) = ceCycles K n p ⊓ ceCocycles K n p ∧
          LinearMap.ker (ceLaplacian K n p) ⊔ ceBoundaries K n p ⊔ ceCoboundaries K n p = ⊤ ∧
          Module.finrank K (ceHomology K n p) =
            Module.finrank K (LinearMap.ker (ceLaplacian K n p))) ∧
      Module.finrank K (ceHomology K n 0) = 1 ∧
      Module.finrank K (ceHomology K n 1) = n ∧
      3 * Module.finrank K (ceHomology K n 2) = n * (n * n - 1) ∧
      (n = 1 →
        Module.finrank K (ceHomology K 1 0) = 1 ∧
        Module.finrank K (ceHomology K 1 1) = 1) ∧
      (n = 2 →
        Module.finrank K (ceHomology K 2 0) = 1 ∧
        Module.finrank K (ceHomology K 2 1) = 2 ∧
        Module.finrank K (ceHomology K 2 2) = 2 ∧
        Module.finrank K (ceHomology K 2 3) = 1) ∧
      (n = 3 →
        Module.finrank K (ceHomology K 3 0) = 1 ∧
        Module.finrank K (ceHomology K 3 1) = 3 ∧
        Module.finrank K (ceHomology K 3 2) = 8 ∧
        Module.finrank K (ceHomology K 3 3) = 12 ∧
        Module.finrank K (ceHomology K 3 4) = 8 ∧
        Module.finrank K (ceHomology K 3 5) = 3 ∧
        Module.finrank K (ceHomology K 3 6) = 1) := by
  intro K _ n
  refine ⟨bracket2_isTwoStepNilpotentLie K n,
    finrank_freeNilp2 K n,
    fun L _ _ br hbr f => freeNilp2_universal K n L br hbr f,
    ceBoundaries_le_ceCycles K n,
    ceCoboundaries_le_ceCocycles K n,
    ceHomology_eq_cohomology K n,
    ceHomology_poincare K n,
    ceHomology_euler_char K n,
    sigg_laplacian_hodge K n,
    finrank_ceHomology_zero K n,
    finrank_ceHomology_one K n,
    finrank_ceHomology_two K n,
    ?_, ?_, ?_⟩
  · rintro rfl
    exact ⟨finrank_ceHomology_zero K 1, finrank_ceHomology_one K 1⟩
  · rintro rfl
    have h0 := finrank_ceHomology_zero K 2
    have h1 := finrank_ceHomology_one K 2
    have h2 : Module.finrank K (ceHomology K 2 2) = 2 := by
      have := finrank_ceHomology_two K 2; omega
    have h3 : Module.finrank K (ceHomology K 2 3) = 1 := by
      have hp := ceHomology_poincare K 2 0 (by decide)
      rw [show 2 + Nat.choose 2 2 - 0 = 3 by decide, h0] at hp
      exact hp.symm
    exact ⟨h0, h1, h2, h3⟩
  · rintro rfl
    have h0 := finrank_ceHomology_zero K 3
    have h1 := finrank_ceHomology_one K 3
    have h2 : Module.finrank K (ceHomology K 3 2) = 8 := by
      have := finrank_ceHomology_two K 3; omega
    have h4 : Module.finrank K (ceHomology K 3 4) = 8 := by
      have hp := ceHomology_poincare K 3 2 (by decide)
      rw [show 3 + Nat.choose 3 2 - 2 = 4 by decide, h2] at hp
      exact hp.symm
    have h5 : Module.finrank K (ceHomology K 3 5) = 3 := by
      have hp := ceHomology_poincare K 3 1 (by decide)
      rw [show 3 + Nat.choose 3 2 - 1 = 5 by decide, h1] at hp
      exact hp.symm
    have h6 : Module.finrank K (ceHomology K 3 6) = 1 := by
      have hp := ceHomology_poincare K 3 0 (by decide)
      rw [show 3 + Nat.choose 3 2 - 0 = 6 by decide, h0] at hp
      exact hp.symm
    have h3 : Module.finrank K (ceHomology K 3 3) = 12 := by
      have he := ceHomology_euler_char K 3 (by decide)
      have hr : (3 + Nat.choose 3 2 + 1) = 7 := by decide
      rw [hr] at he
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at he
      norm_num [h0, h1, h2, h4, h5, h6] at he
      omega
    exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

end

end OMA.S_mo_235670

theorem OMA.solution : type_of% @OMA.S_mo_235670.main :=
  OMA.S_mo_235670.solution
