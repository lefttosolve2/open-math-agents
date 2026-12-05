import OMAStatements.S_mo_369698

namespace OMA.S_mo_369698

section PBW

open Classical

universe u v w

private def deg {I : Type w} (α : I →₀ ℕ) : ℕ :=
  α.sum fun _ n => n

@[simp]
private theorem deg_zero {I : Type w} : deg (0 : I →₀ ℕ) = 0 := by
  simp [deg]

@[simp]
private theorem deg_single {I : Type w} (i : I) (n : ℕ) :
    deg (Finsupp.single i n) = n := by
  simp [deg]

private theorem deg_add {I : Type w} (α β : I →₀ ℕ) :
    deg (α + β) = deg α + deg β := by
  simp only [deg]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private theorem deg_eq_zero_iff {I : Type w} {α : I →₀ ℕ} :
    deg α = 0 ↔ α = 0 := by
  constructor
  · intro h
    ext i
    have hle : α i ≤ deg α := by
      by_cases hi : i ∈ α.support
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
      · rw [Finsupp.notMem_support_iff.mp hi]
        exact Nat.zero_le _
    have h0 : α i = 0 := by omega
    exact h0
  · rintro rfl
    exact deg_zero

private noncomputable def mono {k : Type u} {I : Type w} [Field k] (α : I →₀ ℕ) :
    (I →₀ ℕ) →₀ k :=
  Finsupp.single α 1

private def degLe {k : Type u} {I : Type w} [Field k] (d : ℕ) (p : (I →₀ ℕ) →₀ k) : Prop :=
  ∀ α ∈ p.support, deg α ≤ d

private theorem degLe_mono {k : Type u} {I : Type w} [Field k] {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) {p : (I →₀ ℕ) →₀ k} (hp : degLe d₁ p) : degLe d₂ p :=
  fun α hα => (hp α hα).trans hd

private theorem degLe_zero {k : Type u} {I : Type w} [Field k] (d : ℕ) :
    degLe d (0 : (I →₀ ℕ) →₀ k) := by
  intro α hα
  simp at hα

private theorem degLe_single_one {k : Type u} {I : Type w} [Field k] (α : I →₀ ℕ) :
    degLe (deg α) (mono (k := k) α) := by
  intro β hβ
  have hEq : β = α := by
    have hsub := Finsupp.support_single_subset hβ
    simpa using hsub
  subst hEq
  exact le_rfl

private theorem degLe_mono_add_single {k : Type u} {I : Type w} [Field k]
    (α : I →₀ ℕ) (i : I) :
    degLe (deg α + 1) (mono (k := k) (α + Finsupp.single i 1)) := by
  have h := degLe_single_one (k := k) (α + Finsupp.single i 1)
  rw [deg_add, deg_single] at h
  exact h

private theorem degLe_add {k : Type u} {I : Type w} [Field k] {d : ℕ}
    {p q : (I →₀ ℕ) →₀ k} (hp : degLe d p) (hq : degLe d q) : degLe d (p + q) := by
  intro α hα
  rcases Finset.mem_union.mp (Finsupp.support_add hα) with h | h
  · exact hp α h
  · exact hq α h

private theorem degLe_smul {k : Type u} {I : Type w} [Field k] {d : ℕ}
    (c : k) {p : (I →₀ ℕ) →₀ k} (hp : degLe d p) : degLe d (c • p) := by
  intro α hα
  exact hp α (Finsupp.support_smul hα)

private theorem degLe_sum {k : Type u} {I : Type w} [Field k] {ι : Type*}
    {d : ℕ} (s : Finset ι) (f : ι → (I →₀ ℕ) →₀ k)
    (hf : ∀ x ∈ s, degLe d (f x)) : degLe d (∑ x ∈ s, f x) := by
  induction s using Finset.induction_on with
  | empty => simpa using degLe_zero d
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact degLe_add (hf a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

private noncomputable def minIdx {I : Type w} [LinearOrder I] (α : I →₀ ℕ)
    (hα : α ≠ 0) : I :=
  α.support.min' (Finsupp.support_nonempty_iff.mpr hα)

private noncomputable def tail {I : Type w} [LinearOrder I] (α : I →₀ ℕ)
    (hα : α ≠ 0) : I →₀ ℕ :=
  α - Finsupp.single (minIdx α hα) 1

private theorem minIdx_le {I : Type w} [LinearOrder I] {α : I →₀ ℕ} (hα : α ≠ 0)
    {x : I} (hx : x ∈ α.support) : minIdx α hα ≤ x :=
  Finset.min'_le _ x hx

private theorem minIdx_le_tail {I : Type w} [LinearOrder I] {α : I →₀ ℕ} (hα : α ≠ 0)
    {x : I} (hx : x ∈ (tail α hα).support) : minIdx α hα ≤ x := by
  apply minIdx_le hα
  rw [Finsupp.mem_support_iff] at hx ⊢
  intro h0
  apply hx
  simp [tail, h0]

private theorem tail_add_minIdx {I : Type w} [LinearOrder I] (α : I →₀ ℕ)
    (hα : α ≠ 0) : tail α hα + Finsupp.single (minIdx α hα) 1 = α := by
  ext x
  by_cases hx : x = minIdx α hα
  · subst hx
    have hmem : minIdx α hα ∈ α.support := Finset.min'_mem _ _
    have hpos : 0 < α (minIdx α hα) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
    simp [tail]
    omega
  · simp [tail, hx]

private theorem deg_tail_add_one {I : Type w} [LinearOrder I] (α : I →₀ ℕ)
    (hα : α ≠ 0) : deg (tail α hα) + 1 = deg α := by
  conv_rhs => rw [← tail_add_minIdx α hα, deg_add, deg_single]

private theorem add_single_ne_zero {I : Type w} (β : I →₀ ℕ) (i : I) :
    β + Finsupp.single i 1 ≠ 0 := by
  intro h
  have := congrArg (fun f : I →₀ ℕ => f i) h
  simp at this

private theorem minIdx_add_single {I : Type w} [LinearOrder I] {β : I →₀ ℕ} {i : I}
    (hβ : ∀ x ∈ β.support, i ≤ x) :
    minIdx (β + Finsupp.single i 1) (add_single_ne_zero β i) = i := by
  apply le_antisymm
  · apply minIdx_le
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  · have hm := Finset.min'_mem (β + Finsupp.single i 1).support
      (Finsupp.support_nonempty_iff.mpr (add_single_ne_zero β i))
    rcases Finset.mem_union.mp (Finsupp.support_add hm) with h | h
    · exact hβ _ h
    · have hsub := Finsupp.support_single_subset h
      rw [Finset.mem_singleton] at hsub
      exact le_of_eq hsub.symm

private theorem tail_add_single {I : Type w} [LinearOrder I] {β : I →₀ ℕ} {i : I}
    (hβ : ∀ x ∈ β.support, i ≤ x) :
    tail (β + Finsupp.single i 1) (add_single_ne_zero β i) = β := by
  simp [tail, minIdx_add_single hβ]

private noncomputable def extendD {k : Type u} {g : Type v} {I : Type w}
    [Field k] [LieRing g] [LieAlgebra k g]
    (b : Module.Basis I k g) (d : ℕ)
    (f : I → (β : I →₀ ℕ) → deg β ≤ d → ((I →₀ ℕ) →₀ k))
    (x : g) (p : (I →₀ ℕ) →₀ k) (hp : degLe d p) : (I →₀ ℕ) →₀ k :=
  ∑ β ∈ p.support.attach,
    p β.1 • ∑ l ∈ (b.repr x).support, (b.repr x l) • f l β.1 (hp β.1 β.2)

private theorem degLe_extendD {k : Type u} {g : Type v} {I : Type w}
    [Field k] [LieRing g] [LieAlgebra k g]
    (b : Module.Basis I k g) (d m : ℕ)
    (f : I → (β : I →₀ ℕ) → deg β ≤ d → ((I →₀ ℕ) →₀ k))
    (hf : ∀ l β hβ, degLe (deg β + 1) (f l β hβ))
    (x : g) (p : (I →₀ ℕ) →₀ k) (hp : degLe d p) (hpm : degLe m p) :
    degLe (m + 1) (extendD b d f x p hp) := by
  apply degLe_sum
  intro β _
  apply degLe_smul
  apply degLe_sum
  intro l _
  apply degLe_smul
  exact degLe_mono (Nat.add_le_add_right (hpm β.1 β.2) 1) (hf l β.1 _)

private theorem extendD_congr {k : Type u} {g : Type v} {I : Type w}
    [Field k] [LieRing g] [LieAlgebra k g]
    (b : Module.Basis I k g) {d₁ d₂ : ℕ}
    (f₁ : I → (β : I →₀ ℕ) → deg β ≤ d₁ → ((I →₀ ℕ) →₀ k))
    (f₂ : I → (β : I →₀ ℕ) → deg β ≤ d₂ → ((I →₀ ℕ) →₀ k))
    (hfg : ∀ l β h₁ h₂, f₁ l β h₁ = f₂ l β h₂)
    (x : g) (p : (I →₀ ℕ) →₀ k) (hp₁ : degLe d₁ p) (hp₂ : degLe d₂ p) :
    extendD b d₁ f₁ x p hp₁ = extendD b d₂ f₂ x p hp₂ := by
  unfold extendD
  refine Finset.sum_congr rfl ?_
  intro β _
  congr 1
  refine Finset.sum_congr rfl ?_
  intro l _
  congr 1
  exact hfg l β.1 _ _

private noncomputable def actAux {k : Type u} {g : Type v} {I : Type w}
    [Field k] [LieRing g] [LieAlgebra k g] [LinearOrder I]
    (b : Module.Basis I k g) :
    (d : ℕ) → (i : I) → (α : I →₀ ℕ) → deg α ≤ d →
      { p : (I →₀ ℕ) →₀ k //
        degLe (deg α + 1) p ∧ degLe (deg α) (p - mono (α + Finsupp.single i 1)) }
  | 0, i, α, hα =>
    ⟨mono (α + Finsupp.single i 1),
      ⟨degLe_mono_add_single α i, by rw [sub_self]; exact degLe_zero _⟩⟩
  | d + 1, i, α, hα =>
    if h0 : α = 0 then
      ⟨mono (α + Finsupp.single i 1),
        ⟨degLe_mono_add_single α i, by rw [sub_self]; exact degLe_zero _⟩⟩
    else
      let j := minIdx α h0
      let α' := tail α h0
      have hdeg : deg α' + 1 = deg α := deg_tail_add_one α h0
      have hα' : deg α' ≤ d := by omega
      if hij : i ≤ j then
        ⟨mono (α + Finsupp.single i 1),
          ⟨degLe_mono_add_single α i, by rw [sub_self]; exact degLe_zero _⟩⟩
      else
        let qRes := actAux b d i α' hα'
        let r := qRes.1 - mono (α' + Finsupp.single i 1)
        have hr : degLe (deg α') r := qRes.2.2
        have hrd : degLe d r := degLe_mono hα' hr
        have hmα' : degLe d (mono α') := degLe_mono hα' (degLe_single_one α')
        let f := fun l β hβ => (actAux b d l β hβ).1
        have hf : ∀ l β hβ, degLe (deg β + 1) (f l β hβ) :=
          fun l β hβ => (actAux b d l β hβ).2.1
        let t1 := extendD b d f (b j) r hrd
        let t2 := extendD b d f ⁅b i, b j⁆ (mono α') hmα'
        have ht1 : degLe (deg α) t1 := by
          simpa [hdeg] using degLe_extendD b d (deg α') f hf (b j) r hrd hr
        have ht2 : degLe (deg α) t2 := by
          simpa [hdeg] using
            degLe_extendD b d (deg α') f hf ⁅b i, b j⁆ (mono α') hmα' (degLe_single_one α')
        have hrem : degLe (deg α) (t1 + t2) := degLe_add ht1 ht2
        ⟨mono (α + Finsupp.single i 1) + (t1 + t2),
          ⟨degLe_add (degLe_mono_add_single α i) (degLe_mono (Nat.le_succ _) hrem),
            by simpa [add_sub_cancel_left] using hrem⟩⟩

private theorem actAux_irrel {k : Type u} {g : Type v} {I : Type w}
    [Field k] [LieRing g] [LieAlgebra k g] [LinearOrder I]
    (b : Module.Basis I k g) :
    ∀ (d₁ d₂ : ℕ) (i : I) (α : I →₀ ℕ) (h₁ : deg α ≤ d₁) (h₂ : deg α ≤ d₂),
      (actAux b d₁ i α h₁).1 = (actAux b d₂ i α h₂).1 := by
  intro d₁
  induction d₁ with
  | zero =>
    intro d₂ i α h₁ h₂
    have h0 : α = 0 := deg_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h₁)
    cases d₂ with
    | zero => rfl
    | succ d₂' => simp [actAux, h0]
  | succ d₁' ih =>
    intro d₂ i α h₁ h₂
    by_cases h0 : α = 0
    · cases d₂ with
      | zero => simp [actAux, h0]
      | succ d₂' => simp [actAux, h0]
    · have hpos : 0 < deg α := Nat.pos_of_ne_zero (mt deg_eq_zero_iff.mp h0)
      cases d₂ with
      | zero => omega
      | succ d₂' =>
        dsimp only [actAux]
        rw [dif_neg h0, dif_neg h0]
        by_cases hij : i ≤ minIdx α h0
        · rw [dif_pos hij, dif_pos hij]
        · rw [dif_neg hij, dif_neg hij]
          dsimp only
          have hdeg : deg (tail α h0) + 1 = deg α := deg_tail_add_one α h0
          have hα'₁ : deg (tail α h0) ≤ d₁' := by omega
          have hα'₂ : deg (tail α h0) ≤ d₂' := by omega
          have hq : (actAux b d₁' i (tail α h0) hα'₁).1 =
              (actAux b d₂' i (tail α h0) hα'₂).1 := ih d₂' i (tail α h0) hα'₁ hα'₂
          congr 1
          congr 1
          · simp only [hq]
            exact extendD_congr b _ _ (fun l β hβ₁ hβ₂ => ih d₂' l β hβ₁ hβ₂)
              (b (minIdx α h0)) _ _ _
          · exact extendD_congr b _ _ (fun l β hβ₁ hβ₂ => ih d₂' l β hβ₁ hβ₂)
              ⁅b i, b (minIdx α h0)⁆ (mono (tail α h0)) _ _

private noncomputable def actMono {k : Type u} {g : Type v} {I : Type w}
    [Field k] [LieRing g] [LieAlgebra k g] [LinearOrder I]
    (b : Module.Basis I k g) (i : I) (α : I →₀ ℕ) : (I →₀ ℕ) →₀ k :=
  (actAux b (deg α) i α le_rfl).1

private theorem actMono_eq_actAux {k : Type u} {g : Type v} {I : Type w}
    [Field k] [LieRing g] [LieAlgebra k g] [LinearOrder I]
    (b : Module.Basis I k g) {d : ℕ} (i : I) (α : I →₀ ℕ) (hα : deg α ≤ d) :
    actMono b i α = (actAux b d i α hα).1 :=
  actAux_irrel b (deg α) d i α le_rfl hα

private theorem degLe_actMono_sub {k : Type u} {g : Type v} {I : Type w}
    [Field k] [LieRing g] [LieAlgebra k g] [LinearOrder I]
    (b : Module.Basis I k g) (i : I) (α : I →₀ ℕ) :
    degLe (deg α) (actMono b i α - mono (α + Finsupp.single i 1)) :=
  (actAux b (deg α) i α le_rfl).2.2

private noncomputable def actLin {k : Type u} {g : Type v} {I : Type w}
    [Field k] [LieRing g] [LieAlgebra k g] [LinearOrder I]
    (b : Module.Basis I k g) :
    g →ₗ[k] ((I →₀ ℕ) →₀ k) →ₗ[k] ((I →₀ ℕ) →₀ k) :=
  (Finsupp.linearCombination k fun i =>
    Finsupp.linearCombination k (actMono b i)).comp b.repr.toLinearMap

@[simp]
private theorem actLin_basis_mono {k : Type u} {g : Type v} {I : Type w}
    [Field k] [LieRing g] [LieAlgebra k g] [LinearOrder I]
    (b : Module.Basis I k g) (i : I) (α : I →₀ ℕ) :
    actLin b (b i) (mono α) = actMono b i α := by
  simp [actLin, mono]

private theorem actLin_eq_sum {k : Type u} {g : Type v} {I : Type w}
    [Field k] [LieRing g] [LieAlgebra k g] [LinearOrder I]
    (b : Module.Basis I k g) (x : g) (p : (I →₀ ℕ) →₀ k) :
    actLin b x p =
      ∑ β ∈ p.support, p β • ∑ l ∈ (b.repr x).support, (b.repr x l) • actMono b l β := by
  simp only [actLin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.linearCombination_apply]
  rw [Finsupp.sum, LinearMap.coe_sum, Finset.sum_apply]
  simp only [LinearMap.smul_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro β _
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [smul_comm]

private theorem actLin_eq_extendD {k : Type u} {g : Type v} {I : Type w}
    [Field k] [LieRing g] [LieAlgebra k g] [LinearOrder I]
    (b : Module.Basis I k g) (d : ℕ) (x : g) (p : (I →₀ ℕ) →₀ k) (hp : degLe d p) :
    extendD b d (fun l β hβ => (actAux b d l β hβ).1) x p hp = actLin b x p := by
  rw [actLin_eq_sum]
  unfold extendD
  rw [← Finset.sum_attach p.support
    (fun β => p β • ∑ l ∈ (b.repr x).support, (b.repr x l) • actMono b l β)]
  refine Finset.sum_congr rfl ?_
  intro β _
  congr 1
  refine Finset.sum_congr rfl ?_
  intro l _
  congr 1
  exact (actMono_eq_actAux b l β.1 _).symm

private theorem actMono_zero {k : Type u} {g : Type v} {I : Type w}
    [Field k] [LieRing g] [LieAlgebra k g] [LinearOrder I]
    (b : Module.Basis I k g) (i : I) :
    actMono b i 0 = mono (Finsupp.single i 1) := by
  simp [actMono, actAux]

private theorem actMono_of_le {k : Type u} {g : Type v} {I : Type w}
    [Field k] [LieRing g] [LieAlgebra k g] [LinearOrder I]
    (b : Module.Basis I k g) (i : I) {α : I →₀ ℕ}
    (h : ∀ x ∈ α.support, i ≤ x) :
    actMono b i α = mono (α + Finsupp.single i 1) := by
  by_cases h0 : α = 0
  · subst h0
    simpa using actMono_zero b i
  · have hm : i ≤ minIdx α h0 := h _ (Finset.min'_mem _ _)
    have hdeg : 1 ≤ deg α := Nat.pos_of_ne_zero (mt deg_eq_zero_iff.mp h0)
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : deg α ≠ 0)
    rw [actMono_eq_actAux b i α (by omega : deg α ≤ d + 1)]
    dsimp only [actAux]
    rw [dif_neg h0, dif_pos hm]

private theorem actMono_rec {k : Type u} {g : Type v} {I : Type w}
    [Field k] [LieRing g] [LieAlgebra k g] [LinearOrder I]
    (b : Module.Basis I k g) {i : I} {α : I →₀ ℕ} (h0 : α ≠ 0)
    (hlt : minIdx α h0 < i) :
    actMono b i α =
      actLin b (b (minIdx α h0)) (actMono b i (tail α h0)) +
      actLin b ⁅b i, b (minIdx α h0)⁆ (mono (tail α h0)) := by
  have hdeg : deg (tail α h0) + 1 = deg α := deg_tail_add_one α h0
  have hij : ¬ i ≤ minIdx α h0 := not_le.mpr hlt
  have hspec : actMono b i α =
      mono (α + Finsupp.single i 1) +
        (actLin b (b (minIdx α h0)) (actMono b i (tail α h0) - mono (tail α h0 + Finsupp.single i 1)) +
         actLin b ⁅b i, b (minIdx α h0)⁆ (mono (tail α h0))) := by
    rw [actMono_eq_actAux b i α (by omega : deg α ≤ deg (tail α h0) + 1)]
    dsimp only [actAux]
    rw [dif_neg h0, dif_neg hij]
    dsimp only
    rw [actLin_eq_extendD, actLin_eq_extendD, actMono_eq_actAux b i (tail α h0) le_rfl]
  have hlead : actLin b (b (minIdx α h0)) (mono (tail α h0 + Finsupp.single i 1)) =
      mono (α + Finsupp.single i 1) := by
    rw [actLin_basis_mono, actMono_of_le]
    · have ht := tail_add_minIdx α h0
      congr 1
      calc
        tail α h0 + Finsupp.single i 1 + Finsupp.single (minIdx α h0) 1
          = (tail α h0 + Finsupp.single (minIdx α h0) 1) + Finsupp.single i 1 := by abel
        _ = α + Finsupp.single i 1 := by rw [ht]
    · intro x hx
      rcases Finset.mem_union.mp (Finsupp.support_add hx) with h | h
      · exact minIdx_le_tail h0 h
      · have hsub := Finsupp.support_single_subset h
        rw [Finset.mem_singleton] at hsub
        exact le_of_lt (hsub ▸ hlt)
  rw [hspec, map_sub, hlead]
  abel

private theorem actLin_bracket_of_basis {k : Type u} {g : Type v} {I : Type w}
    [Field k] [LieRing g] [LieAlgebra k g] [LinearOrder I]
    (b : Module.Basis I k g) (x y : g) (p : (I →₀ ℕ) →₀ k)
    (hbasis : ∀ β ∈ p.support, ∀ (i l : I),
      actLin b (b i) (actLin b (b l) (mono β)) -
        actLin b (b l) (actLin b (b i) (mono β)) =
      actLin b ⁅b i, b l⁆ (mono β)) :
    actLin b x (actLin b y p) - actLin b y (actLin b x p) = actLin b ⁅x, y⁆ p := by
  have hp_sum : p = ∑ β ∈ p.support, p β • mono β := by
    ext γ
    simp only [mono, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul, mul_boole]
    by_cases hγ : γ ∈ p.support
    · simp [Finset.sum_ite_eq', hγ]
    · simp [Finset.sum_ite_eq', hγ, Finsupp.notMem_support_iff.mp hγ]
  have hx_sum : x = ∑ i ∈ (b.repr x).support, (b.repr x i) • b i := by
    conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  have hy_sum : y = ∑ l ∈ (b.repr y).support, (b.repr y l) • b l := by
    conv_lhs => rw [← b.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum]
  have hxy_sum : ⁅x, y⁆ = ∑ i ∈ (b.repr x).support, ∑ l ∈ (b.repr y).support,
      (b.repr x i) • (b.repr y l) • ⁅b i, b l⁆ := by
    conv_lhs => rw [hx_sum, hy_sum, sum_lie]
    simp_rw [lie_sum, smul_lie, lie_smul]
  conv_lhs => rw [hp_sum, hx_sum, hy_sum]
  conv_rhs => rw [hp_sum, hxy_sum]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro β hβ
  rw [← smul_sub]
  congr 1
  simp only [Finset.smul_sum]
  conv_lhs =>
    arg 1
    rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [smul_smul, smul_smul, smul_smul, mul_comm ((b.repr y) l), ← smul_sub]
  congr 1
  exact hbasis β hβ i l

private theorem bracket_comm_base {k : Type u} {g : Type v} {I : Type w}
    [Field k] [LieRing g] [LieAlgebra k g] [LinearOrder I]
    (b : Module.Basis I k g) {i l : I} (hli : l < i) {α : I →₀ ℕ}
    (hmin : ∀ x ∈ α.support, l ≤ x) :
    actLin b (b i) (actLin b (b l) (mono α)) -
      actLin b (b l) (actLin b (b i) (mono α)) =
    actLin b ⁅b i, b l⁆ (mono α) := by
  simp only [actLin_basis_mono]
  rw [actMono_of_le b l hmin, actLin_basis_mono]
  have hne : α + Finsupp.single l 1 ≠ 0 := add_single_ne_zero α l
  have hm : minIdx (α + Finsupp.single l 1) hne = l := minIdx_add_single hmin
  have ht : tail (α + Finsupp.single l 1) hne = α := tail_add_single hmin
  have hrec := actMono_rec b hne (hm ▸ hli)
  simp only [hm, ht] at hrec
  rw [hrec, add_sub_cancel_left]

private theorem comm_lt_min {k : Type u} {g : Type v} {I : Type w}
    [Field k] [LieRing g] [LieAlgebra k g] [LinearOrder I]
    (b : Module.Basis I k g) {d : ℕ}
    (ih_lin : ∀ (x y : g) (p : (I →₀ ℕ) →₀ k), degLe d p →
      actLin b x (actLin b y p) - actLin b y (actLin b x p) = actLin b ⁅x, y⁆ p)
    {j m n : I} (hjm : j < m) (hjn : j < n) {α' : I →₀ ℕ} (hα' : deg α' ≤ d)
    (hj_tail : ∀ x ∈ α'.support, j ≤ x) :
    actLin b (b m) (actLin b (b j) (actMono b n α')) -
      actLin b (b j) (actLin b (b m) (actMono b n α')) =
    actLin b ⁅b m, b j⁆ (actMono b n α') := by
  set q := actMono b n α'
  set r := q - mono (α' + Finsupp.single n 1)
  have hq_split : q = mono (α' + Finsupp.single n 1) + r := by simp [r]
  have hr_deg : degLe d r := degLe_mono hα' (degLe_actMono_sub b n α')
  have h_lead : actLin b (b m) (actLin b (b j) (mono (α' + Finsupp.single n 1))) -
      actLin b (b j) (actLin b (b m) (mono (α' + Finsupp.single n 1))) =
      actLin b ⁅b m, b j⁆ (mono (α' + Finsupp.single n 1)) := by
    apply bracket_comm_base b hjm
    intro x hx
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with hx' | hx'
    · exact hj_tail x hx'
    · have hsub := Finsupp.support_single_subset hx'
      rw [Finset.mem_singleton] at hsub
      exact le_of_lt (hsub ▸ hjn)
  have h_rem := ih_lin (b m) (b j) r hr_deg
  rw [hq_split, map_add, map_add, map_add, map_add, map_add]
  calc
    actLin b (b m) (actLin b (b j) (mono (α' + Finsupp.single n 1))) +
        actLin b (b m) (actLin b (b j) r) -
        (actLin b (b j) (actLin b (b m) (mono (α' + Finsupp.single n 1))) +
          actLin b (b j) (actLin b (b m) r))
      = (actLin b (b m) (actLin b (b j) (mono (α' + Finsupp.single n 1))) -
          actLin b (b j) (actLin b (b m) (mono (α' + Finsupp.single n 1)))) +
        (actLin b (b m) (actLin b (b j) r) - actLin b (b j) (actLin b (b m) r)) := by abel
    _ = actLin b ⁅b m, b j⁆ (mono (α' + Finsupp.single n 1)) +
        actLin b ⁅b m, b j⁆ r := by rw [h_lead, h_rem]

private theorem bracket_comm_deg {k : Type u} {g : Type v} {I : Type w}
    [Field k] [LieRing g] [LieAlgebra k g] [LinearOrder I]
    (b : Module.Basis I k g) :
    ∀ (d : ℕ) (α : I →₀ ℕ), deg α ≤ d → ∀ (i l : I),
      actLin b (b i) (actLin b (b l) (mono α)) -
        actLin b (b l) (actLin b (b i) (mono α)) =
      actLin b ⁅b i, b l⁆ (mono α) := by
  intro d
  induction d with
  | zero =>
    intro α hα i l
    have h0 : α = 0 := deg_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hα)
    subst h0
    rcases lt_trichotomy i l with hil | rfl | hli
    · have h := bracket_comm_base b hil (α := 0) (fun _ hx => by simp at hx)
      rw [← lie_skew (b i) (b l), map_neg, LinearMap.neg_apply, ← h]
      abel
    · simp
    · exact bracket_comm_base b hli (α := 0) (fun _ hx => by simp at hx)
  | succ d ih =>
    have ih_lin : ∀ (x y : g) (p : (I →₀ ℕ) →₀ k), degLe d p →
        actLin b x (actLin b y p) - actLin b y (actLin b x p) = actLin b ⁅x, y⁆ p := by
      intro x y p hp
      exact actLin_bracket_of_basis b x y p (fun β hβ i l => ih β (hp β hβ) i l)
    have step_lt : ∀ (α : I →₀ ℕ), deg α ≤ d + 1 → ∀ (i l : I), l < i →
        actLin b (b i) (actLin b (b l) (mono α)) -
          actLin b (b l) (actLin b (b i) (mono α)) =
        actLin b ⁅b i, b l⁆ (mono α) := by
      intro α hα i l hli
      by_cases h0 : α = 0
      · subst h0
        exact ih 0 (Nat.zero_le d) i l
      by_cases hmin : ∀ x ∈ α.support, l ≤ x
      · exact bracket_comm_base b hli hmin
      · have hjl : minIdx α h0 < l := by
          by_contra hge
          apply hmin
          intro x hx
          exact (not_lt.mp hge).trans (minIdx_le h0 hx)
        have hji : minIdx α h0 < i := hjl.trans hli
        set j := minIdx α h0
        set α' := tail α h0
        have hdeg : deg α' + 1 = deg α := deg_tail_add_one α h0
        have hα' : deg α' ≤ d := by omega
        have hj_tail : ∀ x ∈ α'.support, j ≤ x := fun x hx => minIdx_le_tail h0 hx
        have hmono_α : actMono b j α' = mono α := by
          rw [actMono_of_le b j hj_tail, tail_add_minIdx α h0]
        have comm_jl := comm_lt_min b ih_lin hjl hji hα' hj_tail
        have comm_ji := comm_lt_min b ih_lin hji hjl hα' hj_tail
        have h_inner : actLin b (b i) (actMono b l α') - actLin b (b l) (actMono b i α') =
            actLin b ⁅b i, b l⁆ (mono α') := by
          simpa only [actLin_basis_mono] using ih α' hα' i l
        have h_c1 : actLin b (b i) (actLin b ⁅b l, b j⁆ (mono α')) -
            actLin b ⁅b l, b j⁆ (actMono b i α') =
            actLin b ⁅b i, ⁅b l, b j⁆⁆ (mono α') := by
          simpa [actLin_basis_mono] using
            ih_lin (b i) ⁅b l, b j⁆ (mono α') (degLe_mono hα' (degLe_single_one α'))
        have h_c2 : actLin b ⁅b i, b j⁆ (actMono b l α') -
            actLin b (b l) (actLin b ⁅b i, b j⁆ (mono α')) =
            actLin b ⁅⁅b i, b j⁆, b l⁆ (mono α') := by
          simpa [actLin_basis_mono] using
            ih_lin ⁅b i, b j⁆ (b l) (mono α') (degLe_mono hα' (degLe_single_one α'))
        have h_c3 : actLin b (b j) (actLin b ⁅b i, b l⁆ (mono α')) -
            actLin b ⁅b i, b l⁆ (mono α) =
            actLin b ⁅b j, ⁅b i, b l⁆⁆ (mono α') := by
          have h := ih_lin (b j) ⁅b i, b l⁆ (mono α') (degLe_mono hα' (degLe_single_one α'))
          simpa [actLin_basis_mono, hmono_α] using h
        have h_jacobi : ⁅b i, ⁅b l, b j⁆⁆ + ⁅⁅b i, b j⁆, b l⁆ + ⁅b j, ⁅b i, b l⁆⁆ = 0 := by
          have hj1 := lie_jacobi (b i) (b l) (b j)
          have hj2 : ⁅⁅b i, b j⁆, b l⁆ = -⁅b l, ⁅b i, b j⁆⁆ := (lie_skew _ _).symm
          have hj3 : ⁅b l, ⁅b j, b i⁆⁆ = -⁅b l, ⁅b i, b j⁆⁆ := by
            rw [← lie_skew (b i) (b j), lie_neg]
            rw [neg_neg]
          rw [hj2, ← hj3]
          exact hj1
        simp only [actLin_basis_mono]
        rw [actMono_rec b h0 hjl, actMono_rec b h0 hji]
        simp only [map_add]
        have h_step : actLin b (b i) (actLin b (b j) (actMono b l α')) -
            actLin b (b l) (actLin b (b j) (actMono b i α')) =
            actLin b (b j) (actLin b ⁅b i, b l⁆ (mono α')) +
            actLin b ⁅b i, b j⁆ (actMono b l α') -
            actLin b ⁅b l, b j⁆ (actMono b i α') := by
          have h_j_inner := congrArg (actLin b (b j)) h_inner
          rw [map_sub] at h_j_inner
          rw [eq_add_of_sub_eq comm_ji, eq_add_of_sub_eq comm_jl, ← h_j_inner]
          abel
        have h_zero : actLin b ⁅b i, ⁅b l, b j⁆⁆ (mono α') +
            actLin b ⁅⁅b i, b j⁆, b l⁆ (mono α') +
            actLin b ⁅b j, ⁅b i, b l⁆⁆ (mono α') = 0 := by
          have hz : actLin b (⁅b i, ⁅b l, b j⁆⁆ + ⁅⁅b i, b j⁆, b l⁆ + ⁅b j, ⁅b i, b l⁆⁆)
              (mono α') = 0 := by
            rw [h_jacobi, map_zero, LinearMap.zero_apply]
          simpa only [map_add, LinearMap.add_apply] using hz
        dsimp only [j, α'] at h_step h_c1 h_c2 h_c3 h_zero ⊢
        rw [eq_add_of_sub_eq h_step]
        have hc1' := eq_add_of_sub_eq h_c1
        have hc2' : actLin b (b l) (actLin b ⁅b i, b (minIdx α h0)⁆ (mono (tail α h0))) =
            actLin b ⁅b i, b (minIdx α h0)⁆ (actMono b l (tail α h0)) -
              actLin b ⁅⁅b i, b (minIdx α h0)⁆, b l⁆ (mono (tail α h0)) := by
          rw [← h_c2]
          abel
        have hc3' := eq_add_of_sub_eq h_c3
        rw [hc1', hc2', hc3']
        calc
          _ = actLin b ⁅b i, b l⁆ (mono α) +
              (actLin b ⁅b i, ⁅b l, b (minIdx α h0)⁆⁆ (mono (tail α h0)) +
                actLin b ⁅⁅b i, b (minIdx α h0)⁆, b l⁆ (mono (tail α h0)) +
                actLin b ⁅b (minIdx α h0), ⁅b i, b l⁆⁆ (mono (tail α h0))) := by abel
          _ = actLin b ⁅b i, b l⁆ (mono α) := by rw [h_zero, add_zero]
    intro α hα i l
    rcases lt_trichotomy l i with hli | rfl | hil
    · exact step_lt α hα i l hli
    · simp
    · have h := step_lt α hα l i hil
      rw [← lie_skew (b i) (b l), map_neg, LinearMap.neg_apply, ← h]
      abel

private theorem pbw_leibniz {k : Type u} {g : Type v} {I : Type w}
    [Field k] [LieRing g] [LieAlgebra k g] [LinearOrder I]
    (b : Module.Basis I k g) (x y : g) (p : (I →₀ ℕ) →₀ k) :
    actLin b x (actLin b y p) = actLin b ⁅x, y⁆ p + actLin b y (actLin b x p) := by
  apply sub_eq_iff_eq_add.mp
  exact actLin_bracket_of_basis b x y p
    (fun β _ i l => bracket_comm_deg b (deg β) β le_rfl i l)

end PBW

section IdealAndQuotient

open Classical

universe u v

private def hasH {IK Ih : Type v} (α : IK ⊕ Ih →₀ ℕ) : Prop :=
  ∃ i : Ih, Sum.inr i ∈ α.support

private def allH {IK Ih : Type v} (α : IK ⊕ Ih →₀ ℕ) : Prop :=
  ∀ x ∈ α.support, ∃ i : Ih, x = Sum.inr i

private theorem allH_zero {IK Ih : Type v} : allH (0 : IK ⊕ Ih →₀ ℕ) := by
  intro x hx
  simp at hx

private theorem allH_tail {IK Ih : Type v} [LinearOrder (IK ⊕ Ih)]
    {α : IK ⊕ Ih →₀ ℕ} (h0 : α ≠ 0) (ha : allH α) : allH (tail α h0) := by
  intro x hx
  apply ha
  rw [Finsupp.mem_support_iff] at hx ⊢
  intro hzero
  apply hx
  simp [tail, hzero]

private theorem hasH_add_single_left {IK Ih : Type v} (α : IK ⊕ Ih →₀ ℕ)
    (l : IK ⊕ Ih) (hα : hasH α) : hasH (α + Finsupp.single l 1) := by
  rcases hα with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  rw [Finsupp.mem_support_iff, Finsupp.add_apply]
  have hpos : 0 < α (Sum.inr i) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  omega

private theorem hasH_add_single_inr {IK Ih : Type v} (α : IK ⊕ Ih →₀ ℕ) (i : Ih) :
    hasH (α + Finsupp.single (Sum.inr i) 1) := by
  refine ⟨i, ?_⟩
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
  omega

private theorem allH_add_single_inr {IK Ih : Type v} {α : IK ⊕ Ih →₀ ℕ} (ha : allH α) (i : Ih) :
    allH (α + Finsupp.single (Sum.inr i) 1) := by
  intro x hx
  rcases Finset.mem_union.mp (Finsupp.support_add hx) with h | h
  · exact ha x h
  · have hsub := Finsupp.support_single_subset h
    rw [Finset.mem_singleton] at hsub
    exact ⟨i, hsub⟩

private theorem pbw_result {k : Type u} {g : Type v} [Field k] [LieRing g] [LieAlgebra k g]
    (h : LieSubalgebra k g) :
    ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module k V)
      (_ : LieRingModule g V) (_ : LieModule k g V) (v : V),
      (h : Set g) = {x : g | ⁅x, v⁆ = 0} ∧
      ∃ e : (g ⧸ h.toSubmodule) ≃ₗ[k] LinearMap.range (actionMap k g v),
        ∀ x : g, e (Submodule.Quotient.mk x) = ⟨⁅x, v⁆, LinearMap.mem_range_self _ x⟩ := by
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl h.toSubmodule
  let eKH : (K × h) ≃ₗ[k] g := Submodule.prodEquivOfIsCompl K h.toSubmodule hK.symm
  let bK := Module.Basis.ofVectorSpace k K
  let bh := Module.Basis.ofVectorSpace k h
  let IK := Module.Basis.ofVectorSpaceIndex k K
  let Ih := Module.Basis.ofVectorSpaceIndex k h
  letI : LinearOrder (IK ⊕ Ih) := linearOrderOfSTO (Sum.Lex WellOrderingRel WellOrderingRel)
  let b : Module.Basis (IK ⊕ Ih) k g := (bK.prod bh).map eKH
  have h_inl_lt_inr : ∀ (j : IK) (i : Ih), (Sum.inl j : IK ⊕ Ih) < Sum.inr i := by
    intro j i
    change Sum.Lex WellOrderingRel WellOrderingRel (Sum.inl j) (Sum.inr i)
    exact Sum.Lex.sep j i
  have hb_inr_mem : ∀ (i : Ih), b (Sum.inr i) ∈ h := by
    intro i
    have h1 : (bK.prod bh (Sum.inr i)).1 = 0 := Module.Basis.prod_apply_inr_fst bK bh i
    have h2 : b (Sum.inr i) = (bK.prod bh (Sum.inr i)).1 + (bK.prod bh (Sum.inr i)).2 := rfl
    rw [h2, h1]
    simp only [ZeroMemClass.coe_zero, zero_add, SetLike.coe_mem]
  have h_repr_inl_eq_zero : ∀ {x : g}, x ∈ h → ∀ j : IK, b.repr x (Sum.inl j) = 0 := by
    intro x hx j
    have heq : (eKH.symm x).1 = 0 :=
      (Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero K h.toSubmodule hK.symm).mpr hx
    change (bK.prod bh).repr (eKH.symm x) (Sum.inl j) = 0
    rw [Module.Basis.prod_repr_inl, heq, map_zero, Finsupp.zero_apply]
  have h_mem_of_repr_inl : ∀ {x : g}, (∀ j : IK, b.repr x (Sum.inl j) = 0) → x ∈ h := by
    intro x hx
    change x ∈ h.toSubmodule
    rw [← Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero K h.toSubmodule hK.symm]
    apply bK.repr.injective
    ext j
    rw [map_zero, Finsupp.zero_apply]
    exact hx j
  let P := (IK ⊕ Ih →₀ ℕ) →₀ k
  letI : LieRingModule g P :=
    { bracket := fun x p => actLin b x p
      add_lie := fun x y p => by simp only [map_add, LinearMap.add_apply]
      lie_add := fun x p q => by simp only [map_add]
      leibniz_lie := fun x y p => pbw_leibniz b x y p }
  letI : LieModule k g P :=
    { smul_lie := fun c x p => by
        change actLin b (c • x) p = c • actLin b x p
        rw [map_smul, LinearMap.smul_apply]
      lie_smul := fun c x p => by
        change actLin b x (c • p) = c • actLin b x p
        rw [map_smul] }
  let MhSub : Submodule k P := Submodule.span k { p : P | ∃ α, hasH α ∧ p = mono α }
  have h_act_allH : ∀ (d : ℕ) (α : IK ⊕ Ih →₀ ℕ), deg α ≤ d → allH α →
      ∀ (i : Ih), ∀ β ∈ (actMono b (Sum.inr i) α).support, hasH β ∧ allH β := by
    intro d
    induction d with
    | zero =>
      intro α hα _ i β hβ
      have h0 : α = 0 := deg_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hα)
      subst h0
      rw [actMono_zero] at hβ
      have hsub : β = Finsupp.single (Sum.inr i) 1 := by
        simpa [mono] using Finsupp.support_single_subset hβ
      subst hsub
      exact ⟨by simpa using hasH_add_single_inr (0 : IK ⊕ Ih →₀ ℕ) i,
        by simpa using allH_add_single_inr allH_zero i⟩
    | succ d ih =>
      intro α hα ha i β hβ
      by_cases h0 : α = 0
      · subst h0
        exact ih 0 (Nat.zero_le d) allH_zero i β hβ
      by_cases hij : Sum.inr i ≤ minIdx α h0
      · rw [actMono_of_le b (Sum.inr i) (fun x hx => hij.trans (minIdx_le h0 hx))] at hβ
        have hsub : β = α + Finsupp.single (Sum.inr i) 1 := by
          simpa [mono] using Finsupp.support_single_subset hβ
        subst hsub
        exact ⟨hasH_add_single_inr α i, allH_add_single_inr ha i⟩
      · have hlt : minIdx α h0 < Sum.inr i := not_le.mp hij
        have hm_all : ∃ j₀ : Ih, minIdx α h0 = Sum.inr j₀ :=
          ha (minIdx α h0) (Finset.min'_mem _ _)
        rcases hm_all with ⟨j₀, hj₀⟩
        set α' := tail α h0
        have hdeg : deg α' + 1 = deg α := deg_tail_add_one α h0
        have hα' : deg α' ≤ d := by omega
        have ha' : allH α' := allH_tail h0 ha
        have hrec := actMono_rec b h0 hlt
        rw [hrec] at hβ
        rcases Finset.mem_union.mp (Finsupp.support_add hβ) with h1 | h2
        · have hq : ∀ γ ∈ (actMono b (Sum.inr i) α').support, hasH γ ∧ allH γ :=
            fun γ hγ => ih α' hα' ha' i γ hγ
          have h_lead_eq : actLin b (b (minIdx α h0)) (mono (α' + Finsupp.single (Sum.inr i) 1)) =
              mono (α + Finsupp.single (Sum.inr i) 1) := by
            rw [actLin_basis_mono, actMono_of_le]
            · have ht := tail_add_minIdx α h0
              congr 1
              calc
                α' + Finsupp.single (Sum.inr i) 1 + Finsupp.single (minIdx α h0) 1
                  = (α' + Finsupp.single (minIdx α h0) 1) + Finsupp.single (Sum.inr i) 1 := by abel
                _ = α + Finsupp.single (Sum.inr i) 1 := by rw [ht]
            · intro x hx
              rcases Finset.mem_union.mp (Finsupp.support_add hx) with hx' | hx'
              · exact minIdx_le_tail h0 hx'
              · have hsub := Finsupp.support_single_subset hx'
                rw [Finset.mem_singleton] at hsub
                exact le_of_lt (hsub ▸ hlt)
          set r := actMono b (Sum.inr i) α' - mono (α' + Finsupp.single (Sum.inr i) 1)
          have hsplit : actMono b (Sum.inr i) α' = mono (α' + Finsupp.single (Sum.inr i) 1) + r := by
            simp [r]
          have hr_deg : degLe d r := degLe_mono hα' (degLe_actMono_sub b (Sum.inr i) α')
          have hr_all : ∀ γ ∈ r.support, allH γ := by
            intro γ hγ
            rcases Finset.mem_union.mp (Finsupp.support_sub hγ) with hqγ | hmγ
            · exact (hq γ hqγ).2
            · have hsub := Finsupp.support_single_subset hmγ
              rw [Finset.mem_singleton] at hsub
              subst hsub
              exact allH_add_single_inr ha' i
          rw [hsplit, map_add, h_lead_eq] at h1
          rcases Finset.mem_union.mp (Finsupp.support_add h1) with hl | hr_mem
          · have hsub := Finsupp.support_single_subset hl
            rw [Finset.mem_singleton] at hsub
            subst hsub
            exact ⟨hasH_add_single_inr α i, allH_add_single_inr ha i⟩
          · rw [actLin_eq_sum] at hr_mem
            have hex : ∃ γ ∈ r.support, ∃ l ∈ (b.repr (b (minIdx α h0))).support,
                β ∈ (actMono b l γ).support := by
              have h1' := Finsupp.support_finsetSum hr_mem
              rcases Finset.mem_biUnion.mp h1' with ⟨γ, hγ, hγ'⟩
              have h2' := Finsupp.support_smul hγ'
              have h3' := Finsupp.support_finsetSum h2'
              rcases Finset.mem_biUnion.mp h3' with ⟨l, hl, hl'⟩
              exact ⟨γ, hγ, l, hl, Finsupp.support_smul hl'⟩
            rcases hex with ⟨γ, hγ, l, hl, hβγ⟩
            have hl_eq : l = Sum.inr j₀ := by
              rw [b.repr_self] at hl
              have hl' : l = minIdx α h0 := by
                simpa using Finsupp.support_single_subset hl
              exact hl'.trans hj₀
            subst hl_eq
            exact ih γ (hr_deg γ hγ) (hr_all γ hγ) j₀ β hβγ
        · have hbr_mem : ⁅b (Sum.inr i), b (minIdx α h0)⁆ ∈ h := by
            rw [hj₀]
            exact h.lie_mem (hb_inr_mem i) (hb_inr_mem j₀)
          rw [actLin_eq_sum] at h2
          have hex : ∃ γ ∈ (mono (k := k) α').support,
              ∃ l ∈ (b.repr ⁅b (Sum.inr i), b (minIdx α h0)⁆).support,
              β ∈ (actMono b l γ).support := by
            have h1' := Finsupp.support_finsetSum h2
            rcases Finset.mem_biUnion.mp h1' with ⟨γ, hγ, hγ'⟩
            have h2' := Finsupp.support_smul hγ'
            have h3' := Finsupp.support_finsetSum h2'
            rcases Finset.mem_biUnion.mp h3' with ⟨l, hl, hl'⟩
            exact ⟨γ, hγ, l, hl, Finsupp.support_smul hl'⟩
          rcases hex with ⟨γ, hγ, l, hl, hβγ⟩
          have hγα : γ = α' := by
            simpa [mono] using Finsupp.support_single_subset hγ
          subst hγα
          cases l with
          | inl j1 =>
            exfalso
            exact (Finsupp.mem_support_iff.mp hl) (h_repr_inl_eq_zero hbr_mem j1)
          | inr l0 =>
            exact ih α' hα' ha' l0 β hβγ
  have h_act_hasH : ∀ (d : ℕ) (α : IK ⊕ Ih →₀ ℕ), deg α ≤ d → hasH α →
      ∀ (l : IK ⊕ Ih), ∀ β ∈ (actMono b l α).support, hasH β := by
    intro d
    induction d with
    | zero =>
      intro α hα hhas
      exfalso
      have h0 : α = 0 := deg_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hα)
      subst h0
      rcases hhas with ⟨i, hi⟩
      simp at hi
    | succ d ih =>
      intro α hα hhas l β hβ
      by_cases h0 : α = 0
      · subst h0
        rcases hhas with ⟨i, hi⟩
        simp at hi
      by_cases hl : l ≤ minIdx α h0
      · rw [actMono_of_le b l (fun x hx => hl.trans (minIdx_le h0 hx))] at hβ
        have hsub : β = α + Finsupp.single l 1 := by
          simpa [mono] using Finsupp.support_single_subset hβ
        subst hsub
        exact hasH_add_single_left α l hhas
      · have hlt : minIdx α h0 < l := not_le.mp hl
        set j := minIdx α h0
        set α' := tail α h0
        have hdeg : deg α' + 1 = deg α := deg_tail_add_one α h0
        have hα' : deg α' ≤ d := by omega
        rw [actMono_rec b h0 hlt] at hβ
        cases hj : j with
        | inl j0 =>
          have hhas' : hasH α' := by
            rcases hhas with ⟨i, hi⟩
            refine ⟨i, ?_⟩
            rw [Finsupp.mem_support_iff] at hi ⊢
            intro hzero
            apply hi
            rw [← tail_add_minIdx α h0, Finsupp.add_apply, hzero, zero_add,
              Finsupp.single_eq_of_ne]
            change Sum.inr i ≠ j
            rw [hj]
            exact Sum.inr_ne_inl
          rcases Finset.mem_union.mp (Finsupp.support_add hβ) with h1 | h2
          · have hq : ∀ γ ∈ (actMono b l α').support, hasH γ :=
              fun γ hγ => ih α' hα' hhas' l γ hγ
            have h_lead_eq : actLin b (b j) (mono (α' + Finsupp.single l 1)) =
                mono (α + Finsupp.single l 1) := by
              rw [actLin_basis_mono, actMono_of_le]
              · have ht := tail_add_minIdx α h0
                congr 1
                calc
                  α' + Finsupp.single l 1 + Finsupp.single j 1
                    = (α' + Finsupp.single j 1) + Finsupp.single l 1 := by abel
                  _ = α + Finsupp.single l 1 := by rw [ht]
              · intro x hx
                rcases Finset.mem_union.mp (Finsupp.support_add hx) with hx' | hx'
                · exact minIdx_le_tail h0 hx'
                · have hsub := Finsupp.support_single_subset hx'
                  rw [Finset.mem_singleton] at hsub
                  exact le_of_lt (hsub ▸ hlt)
            set r := actMono b l α' - mono (α' + Finsupp.single l 1)
            have hsplit : actMono b l α' = mono (α' + Finsupp.single l 1) + r := by
              simp [r]
            have hr_deg : degLe d r := degLe_mono hα' (degLe_actMono_sub b l α')
            have hr_has : ∀ γ ∈ r.support, hasH γ := by
              intro γ hγ
              rcases Finset.mem_union.mp (Finsupp.support_sub hγ) with hqγ | hmγ
              · exact hq γ hqγ
              · have hsub := Finsupp.support_single_subset hmγ
                rw [Finset.mem_singleton] at hsub
                subst hsub
                exact hasH_add_single_left α' l hhas'
            rw [hsplit, map_add, h_lead_eq] at h1
            rcases Finset.mem_union.mp (Finsupp.support_add h1) with hlead | hr_mem
            · have hsub := Finsupp.support_single_subset hlead
              rw [Finset.mem_singleton] at hsub
              subst hsub
              exact hasH_add_single_left α l hhas
            · rw [actLin_eq_sum] at hr_mem
              have hex : ∃ γ ∈ r.support, ∃ m ∈ (b.repr (b j)).support,
                  β ∈ (actMono b m γ).support := by
                have h1' := Finsupp.support_finsetSum hr_mem
                rcases Finset.mem_biUnion.mp h1' with ⟨γ, hγ, hγ'⟩
                have h2' := Finsupp.support_smul hγ'
                have h3' := Finsupp.support_finsetSum h2'
                rcases Finset.mem_biUnion.mp h3' with ⟨m, hm, hm'⟩
                exact ⟨γ, hγ, m, hm, Finsupp.support_smul hm'⟩
              rcases hex with ⟨γ, hγ, m, _, hβγ⟩
              exact ih γ (hr_deg γ hγ) (hr_has γ hγ) m β hβγ
          · rw [actLin_eq_sum] at h2
            have hex : ∃ γ ∈ (mono (k := k) α').support,
                ∃ m ∈ (b.repr ⁅b l, b j⁆).support, β ∈ (actMono b m γ).support := by
              have h1' := Finsupp.support_finsetSum h2
              rcases Finset.mem_biUnion.mp h1' with ⟨γ, hγ, hγ'⟩
              have h2' := Finsupp.support_smul hγ'
              have h3' := Finsupp.support_finsetSum h2'
              rcases Finset.mem_biUnion.mp h3' with ⟨m, hm, hm'⟩
              exact ⟨γ, hγ, m, hm, Finsupp.support_smul hm'⟩
            rcases hex with ⟨γ, hγ, m, _, hβγ⟩
            have hγα : γ = α' := by
              simpa [mono] using Finsupp.support_single_subset hγ
            subst hγα
            exact ih α' hα' hhas' m β hβγ
        | inr j0 =>
          have ha' : allH α' := by
            intro x hx
            have hle : Sum.inr j0 ≤ x := by
              rw [← hj]
              exact minIdx_le_tail h0 hx
            cases x with
            | inl x0 =>
              exfalso
              exact not_le_of_gt (h_inl_lt_inr x0 j0) hle
            | inr x0 => exact ⟨x0, rfl⟩
          have hl_inr : ∃ l0 : Ih, l = Sum.inr l0 := by
            have hgt : Sum.inr j0 < l := hj ▸ hlt
            cases l with
            | inl l0 =>
              exfalso
              exact lt_asymm (h_inl_lt_inr l0 j0) hgt
            | inr l0 => exact ⟨l0, rfl⟩
          rcases hl_inr with ⟨l0, hl0⟩
          subst hl0
          rcases Finset.mem_union.mp (Finsupp.support_add hβ) with h1 | h2
          · have hq : ∀ γ ∈ (actMono b (Sum.inr l0) α').support, hasH γ ∧ allH γ :=
              fun γ hγ => h_act_allH d α' hα' ha' l0 γ hγ
            have h_lead_eq : actLin b (b j) (mono (α' + Finsupp.single (Sum.inr l0) 1)) =
                mono (α + Finsupp.single (Sum.inr l0) 1) := by
              rw [actLin_basis_mono, actMono_of_le]
              · have ht := tail_add_minIdx α h0
                congr 1
                calc
                  α' + Finsupp.single (Sum.inr l0) 1 + Finsupp.single j 1
                    = (α' + Finsupp.single j 1) + Finsupp.single (Sum.inr l0) 1 := by abel
                  _ = α + Finsupp.single (Sum.inr l0) 1 := by rw [ht]
              · intro x hx
                rcases Finset.mem_union.mp (Finsupp.support_add hx) with hx' | hx'
                · exact minIdx_le_tail h0 hx'
                · have hsub := Finsupp.support_single_subset hx'
                  rw [Finset.mem_singleton] at hsub
                  exact le_of_lt (hsub ▸ hlt)
            set r := actMono b (Sum.inr l0) α' - mono (α' + Finsupp.single (Sum.inr l0) 1)
            have hsplit : actMono b (Sum.inr l0) α' =
                mono (α' + Finsupp.single (Sum.inr l0) 1) + r := by simp [r]
            have hr_deg : degLe d r := degLe_mono hα' (degLe_actMono_sub b (Sum.inr l0) α')
            have hr_has : ∀ γ ∈ r.support, hasH γ := by
              intro γ hγ
              rcases Finset.mem_union.mp (Finsupp.support_sub hγ) with hqγ | hmγ
              · exact (hq γ hqγ).1
              · have hsub := Finsupp.support_single_subset hmγ
                rw [Finset.mem_singleton] at hsub
                subst hsub
                exact hasH_add_single_inr α' l0
            rw [hsplit, map_add, h_lead_eq] at h1
            rcases Finset.mem_union.mp (Finsupp.support_add h1) with hlead | hr_mem
            · have hsub := Finsupp.support_single_subset hlead
              rw [Finset.mem_singleton] at hsub
              subst hsub
              exact hasH_add_single_inr α l0
            · rw [actLin_eq_sum] at hr_mem
              have hex : ∃ γ ∈ r.support, ∃ m ∈ (b.repr (b j)).support,
                  β ∈ (actMono b m γ).support := by
                have h1' := Finsupp.support_finsetSum hr_mem
                rcases Finset.mem_biUnion.mp h1' with ⟨γ, hγ, hγ'⟩
                have h2' := Finsupp.support_smul hγ'
                have h3' := Finsupp.support_finsetSum h2'
                rcases Finset.mem_biUnion.mp h3' with ⟨m, hm, hm'⟩
                exact ⟨γ, hγ, m, hm, Finsupp.support_smul hm'⟩
              rcases hex with ⟨γ, hγ, m, _, hβγ⟩
              exact ih γ (hr_deg γ hγ) (hr_has γ hγ) m β hβγ
          · have hbr_mem : ⁅b (Sum.inr l0), b j⁆ ∈ h := by
              rw [hj]
              exact h.lie_mem (hb_inr_mem l0) (hb_inr_mem j0)
            rw [actLin_eq_sum] at h2
            have hex : ∃ γ ∈ (mono (k := k) α').support,
                ∃ m ∈ (b.repr ⁅b (Sum.inr l0), b j⁆).support,
                β ∈ (actMono b m γ).support := by
              have h1' := Finsupp.support_finsetSum h2
              rcases Finset.mem_biUnion.mp h1' with ⟨γ, hγ, hγ'⟩
              have h2' := Finsupp.support_smul hγ'
              have h3' := Finsupp.support_finsetSum h2'
              rcases Finset.mem_biUnion.mp h3' with ⟨m, hm, hm'⟩
              exact ⟨γ, hγ, m, hm, Finsupp.support_smul hm'⟩
            rcases hex with ⟨γ, hγ, m, hm, hβγ⟩
            have hγα : γ = α' := by
              simpa [mono] using Finsupp.support_single_subset hγ
            subst hγα
            cases m with
            | inl m0 =>
              exfalso
              exact (Finsupp.mem_support_iff.mp hm) (h_repr_inl_eq_zero hbr_mem m0)
            | inr m0 =>
              exact (h_act_allH d α' hα' ha' m0 β hβγ).1
  have h_mem_MhSub_of_support : ∀ {p : P}, (∀ α ∈ p.support, hasH α) → p ∈ MhSub := by
    intro p hp
    have hp_sum : p = ∑ α ∈ p.support, p α • mono α := by
      ext γ
      simp only [mono, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply,
        smul_eq_mul, mul_boole]
      by_cases hγ : γ ∈ p.support
      · simp [Finset.sum_ite_eq', hγ]
      · simp [Finset.sum_ite_eq', hγ, Finsupp.notMem_support_iff.mp hγ]
    rw [hp_sum]
    refine Submodule.sum_mem MhSub ?_
    intro α hα
    exact Submodule.smul_mem MhSub _ (Submodule.subset_span ⟨α, hp α hα, rfl⟩)
  let Mh : LieSubmodule k g P :=
    { MhSub with
      lie_mem := by
        intro x p hp
        change actLin b x p ∈ MhSub
        induction hp using Submodule.span_induction with
        | mem q hq =>
          rcases hq with ⟨α, hhas, rfl⟩
          rw [actLin_eq_sum]
          refine Submodule.sum_mem MhSub ?_
          intro γ hγ
          have hγα : γ = α := by
            simpa [mono] using Finsupp.support_single_subset hγ
          subst hγα
          refine Submodule.smul_mem MhSub _ ?_
          refine Submodule.sum_mem MhSub ?_
          intro l _
          refine Submodule.smul_mem MhSub _ ?_
          apply h_mem_MhSub_of_support
          intro β hβ
          exact h_act_hasH (deg γ) γ le_rfl hhas l β hβ
        | zero => simp
        | add _ _ _ _ ha hb =>
          rw [map_add]
          exact MhSub.add_mem ha hb
        | smul c _ _ ha =>
          rw [map_smul]
          exact MhSub.smul_mem c ha }
  have h_coeff_zero_of_mem : ∀ {p : P}, p ∈ Mh → ∀ {α : IK ⊕ Ih →₀ ℕ}, ¬ hasH α → p α = 0 := by
    intro p hp α hn
    change p ∈ MhSub at hp
    induction hp using Submodule.span_induction with
    | mem q hq =>
      rcases hq with ⟨β, hhas, rfl⟩
      exact Finsupp.single_eq_of_ne (fun heq => hn (heq ▸ hhas))
    | zero => rfl
    | add _ _ _ _ ha hb =>
      rw [Finsupp.add_apply, ha, hb, add_zero]
    | smul c _ _ ha =>
      rw [Finsupp.smul_apply, ha, smul_zero]
  let V := P ⧸ Mh
  let v : V := LieSubmodule.Quotient.mk (mono 0)
  have h_ann : ∀ x : g, ⁅x, v⁆ = 0 ↔ x ∈ h := by
    intro x
    have hact0 : actLin b x (mono 0) =
        ∑ l ∈ (b.repr x).support, (b.repr x l) • mono (Finsupp.single l 1) := by
      rw [actLin_eq_sum]
      have hsupp : (mono (k := k) (I := IK ⊕ Ih) 0).support = {0} := by
        simp [mono]
      rw [hsupp, Finset.sum_singleton]
      have hm0 : mono (k := k) (I := IK ⊕ Ih) 0 0 = 1 := Finsupp.single_eq_same
      rw [hm0, one_smul]
      refine Finset.sum_congr rfl ?_
      intro l _
      rw [actMono_zero]
    constructor
    · intro hxv
      have hmem : actLin b x (mono 0) ∈ Mh := by
        change Submodule.Quotient.mk (p := Mh.toSubmodule) (actLin b x (mono 0)) = 0 at hxv
        exact (Submodule.Quotient.mk_eq_zero Mh.toSubmodule).mp hxv
      apply h_mem_of_repr_inl
      intro j
      have hn : ¬ hasH (Finsupp.single (Sum.inl j : IK ⊕ Ih) 1) := by
        rintro ⟨i, hi⟩
        have hsub := Finsupp.support_single_subset hi
        rw [Finset.mem_singleton] at hsub
        exact Sum.inr_ne_inl hsub
      have hz := h_coeff_zero_of_mem hmem hn
      rw [hact0, Finsupp.finsetSum_apply] at hz
      have hterm : ∀ l ∈ (b.repr x).support,
          ((b.repr x l) • mono (k := k) (Finsupp.single l 1))
            (Finsupp.single (Sum.inl j) 1) =
            if l = Sum.inl j then b.repr x l else 0 := by
        intro l _
        by_cases hlj : l = Sum.inl j
        · subst hlj
          simp [mono]
        · have hne : Finsupp.single l (1 : ℕ) ≠ Finsupp.single (Sum.inl j) 1 := by
            intro heq
            have := congrArg (fun f : IK ⊕ Ih →₀ ℕ => f l) heq
            simp [hlj] at this
          simp [mono, hlj, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hz
      by_cases hj : Sum.inl j ∈ (b.repr x).support
      · simpa [hj] using hz
      · exact Finsupp.notMem_support_iff.mp hj
    · intro hx
      change Submodule.Quotient.mk (p := Mh.toSubmodule) (actLin b x (mono 0)) = 0
      rw [Submodule.Quotient.mk_eq_zero Mh.toSubmodule]
      change actLin b x (mono 0) ∈ MhSub
      rw [hact0]
      apply h_mem_MhSub_of_support
      intro β hβ
      have h1 := Finsupp.support_finsetSum hβ
      rcases Finset.mem_biUnion.mp h1 with ⟨l, hl, hl'⟩
      have h2 := Finsupp.support_smul hl'
      have hsub := Finsupp.support_single_subset h2
      rw [Finset.mem_singleton] at hsub
      subst hsub
      cases l with
      | inl j =>
        exfalso
        exact (Finsupp.mem_support_iff.mp hl) (h_repr_inl_eq_zero hx j)
      | inr i =>
        simpa using hasH_add_single_inr (0 : IK ⊕ Ih →₀ ℕ) i
  have hset : (h : Set g) = {x : g | ⁅x, v⁆ = 0} := by
    ext x
    exact (h_ann x).symm
  have hker : LinearMap.ker (actionMap k g v) = h.toSubmodule := by
    ext x
    simp [actionMap, h_ann x]
  let e : (g ⧸ h.toSubmodule) ≃ₗ[k] LinearMap.range (actionMap k g v) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivRange (actionMap k g v))
  refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, v, hset, e, ?_⟩
  intro x
  rfl

end IdealAndQuotient

private theorem result : type_of% @OMA.S_mo_369698.main := by
  intro k g _ _ _ h
  exact pbw_result h

end OMA.S_mo_369698

theorem OMA.solution : type_of% @OMA.S_mo_369698.main := OMA.S_mo_369698.result
