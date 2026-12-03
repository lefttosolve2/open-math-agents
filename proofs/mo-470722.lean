import OMAStatements.S_mo_470722
import Mathlib

namespace OMA.X_mo_470722

open OMA.S_mo_470722 Cardinal Set Topology

variable {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

lemma dens_le {S : Set X} (hS : Dense S) : dens X ≤ Cardinal.mk S := csInf_le' ⟨S, hS, rfl⟩

lemma dense_small (A : Set X) (hA : ℵ₀ ≤ Cardinal.mk A) (hd : Dense (Submodule.span 𝕜 A : Set X)) :
    dens X ≤ Cardinal.mk A := by
  obtain ⟨K, hKc, hKd⟩ := TopologicalSpace.exists_countable_dense 𝕜
  let g : ∀ n : ℕ, (Fin n → 𝕜 × X) → X := fun n f => ∑ i, (f i).1 • (f i).2
  let Sn : ∀ n : ℕ, Set (Fin n → 𝕜 × X) := fun n => {f | ∀ i, (f i).1 ∈ K ∧ (f i).2 ∈ A}
  let T : Set X := ⋃ n : ℕ, g n '' Sn n
  have hsub : (Submodule.span 𝕜 A : Set X) ⊆ closure T := by
    rw [Submodule.span_eq_iUnion_nat]
    rintro x hx
    simp only [mem_iUnion, mem_image] at hx
    obtain ⟨n, f, hf, rfl⟩ := hx
    let h : (Fin n → 𝕜) → X := fun c => ∑ i, c i • (f i).2
    have hc : Continuous h := by fun_prop
    have hK : Dense (Set.pi univ fun _ : Fin n => K) := dense_pi univ fun _ _ => hKd
    have h1 : (fun i => (f i).1) ∈ closure (Set.pi univ fun _ : Fin n => K) := by
      rw [hK.closure_eq]; exact mem_univ _
    have h2 := image_closure_subset_closure_image hc ⟨_, h1, rfl⟩
    refine closure_mono ?_ h2
    rintro _ ⟨c, hcK, rfl⟩
    refine mem_iUnion.2 ⟨n, fun i => (c i, (f i).2), fun i => ⟨hcK i (mem_univ _), hf i⟩, rfl⟩
  have hT : Dense T := by
    rw [dense_iff_closure_eq, eq_univ_iff_forall]
    intro x
    have : x ∈ closure (Submodule.span 𝕜 A : Set X) := by rw [hd.closure_eq]; exact mem_univ x
    exact (closure_minimal hsub isClosed_closure) this
  refine (dens_le hT).trans ?_
  have hKA : Cardinal.mk (K × A) ≤ Cardinal.mk A := by
    rw [mk_prod, lift_id, lift_id]
    calc Cardinal.mk K * Cardinal.mk A ≤ Cardinal.mk A * Cardinal.mk A := mul_le_mul' (hKc.le_aleph0.trans hA) le_rfl
      _ = Cardinal.mk A := mul_eq_self hA
  have hSn : ∀ n, Cardinal.mk (g n '' Sn n) ≤ Cardinal.mk A := by
    intro n
    refine mk_image_le.trans ?_
    have : Cardinal.mk (Sn n) ≤ Cardinal.mk (Fin n → K × A) := by
      refine mk_le_of_surjective (f := fun (p : Fin n → K × A) =>
        (⟨fun i => ((p i).1.1, (p i).2.1), fun i => ⟨(p i).1.2, (p i).2.2⟩⟩ : Sn n)) ?_
      rintro ⟨f, hf⟩
      exact ⟨fun i => (⟨(f i).1, (hf i).1⟩, ⟨(f i).2, (hf i).2⟩), rfl⟩
    refine this.trans ?_
    rw [← power_def, mk_fin]
    exact (power_le_power_right hKA).trans (power_nat_le hA)
  calc Cardinal.mk T ≤ Cardinal.mk ℕ * ⨆ n, Cardinal.mk (g n '' Sn n) := mk_iUnion_le _
    _ ≤ Cardinal.mk A * Cardinal.mk A := by
      refine mul_le_mul' (by rw [mk_nat]; exact hA) ?_
      exact ciSup_le' hSn
    _ = Cardinal.mk A := mul_eq_self hA

lemma small_not_dense (hinf : ¬ FiniteDimensional 𝕜 X) (B : Set X) (hB : Cardinal.mk B < dens X) :
    ¬ Dense (Submodule.span 𝕜 B : Set X) := by
  intro hd
  rcases lt_or_ge (Cardinal.mk B) ℵ₀ with hfin | hinf'
  · have hBf : B.Finite := lt_aleph0_iff_set_finite.1 hfin
    have : FiniteDimensional 𝕜 (Submodule.span 𝕜 B) := FiniteDimensional.span_of_finite 𝕜 hBf
    have hcl : IsClosed (Submodule.span 𝕜 B : Set X) := Submodule.closed_of_finiteDimensional _
    have htop : Submodule.span 𝕜 B = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ closure (Submodule.span 𝕜 B : Set X) := by rw [hd.closure_eq]; exact mem_univ x
      rwa [hcl.closure_eq] at hx
    apply hinf
    exact Module.Finite.equiv (LinearEquiv.ofTop _ htop)
  · exact absurd (dense_small B hinf' hd) (not_le.2 hB)

lemma sep (M : Submodule 𝕜 X) (hM : IsClosed (M : Set X)) (v : X) (hv : v ∉ M) :
    ∃ f : StrongDual 𝕜 X, (∀ m ∈ M, f m = 0) ∧ f v ≠ 0 := by
  have : IsClosed (M : Set X) := hM
  have h0 : (Submodule.Quotient.mk v : X ⧸ M) ≠ 0 := by
    rwa [Ne, Submodule.Quotient.mk_eq_zero]
  obtain ⟨g, hg⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) h0
  refine ⟨g.comp M.mkQL, fun m hm => ?_, ?_⟩
  · have : (Submodule.Quotient.mk m : X ⧸ M) = 0 := (Submodule.Quotient.mk_eq_zero M).2 hm
    simp [this]
  · simpa using hg

variable (𝕜 X)

noncomputable def seq : (dens X).ord.ToType → X :=
  WellFoundedLT.fix fun i rec =>
    Classical.epsilon fun v : X =>
      v ∉ closure (Submodule.span 𝕜 (range fun j : Iio i => rec j j.2) : Set X)

variable {𝕜 X}

lemma seq_spec (hinf : ¬ FiniteDimensional 𝕜 X) (i : (dens X).ord.ToType) :
    seq 𝕜 X i ∉ closure (Submodule.span 𝕜 (seq 𝕜 X '' Iio i) : Set X) := by
  have he : seq 𝕜 X i = Classical.epsilon fun v : X =>
      v ∉ closure (Submodule.span 𝕜 (range fun j : Iio i => seq 𝕜 X j) : Set X) := by
    rw [seq, WellFoundedLT.fix_eq]
  have hr : (range fun j : Iio i => seq 𝕜 X j) = seq 𝕜 X '' Iio i := by
    rw [image_eq_range]
  rw [he, hr]
  refine Classical.epsilon_spec (p := fun v : X =>
    v ∉ closure (Submodule.span 𝕜 (seq 𝕜 X '' Iio i) : Set X)) ?_
  by_contra hall
  push Not at hall
  apply small_not_dense hinf (seq 𝕜 X '' Iio i)
  · exact mk_image_le.trans_lt (Cardinal.mk_Iio_toType_ord_lt i)
  · rw [dense_iff_closure_eq, eq_univ_iff_forall]
    exact hall


def ann (T : Set X) : Submodule 𝕜 (WeakDual 𝕜 X) where
  carrier := {f | ∀ v ∈ T, f v = 0}
  add_mem' {f g} hf hg v hv := by
    change f v + g v = 0
    rw [hf v hv, hg v hv, add_zero]
  zero_mem' v _ := rfl
  smul_mem' c f hf v hv := by
    change c • f v = 0
    rw [hf v hv, smul_zero]

lemma ann_closed (T : Set X) : IsClosed (ann (𝕜 := 𝕜) T : Set (WeakDual 𝕜 X)) := by
  have : (ann (𝕜 := 𝕜) T : Set (WeakDual 𝕜 X)) = ⋂ v ∈ T, {f : WeakDual 𝕜 X | f v = 0} := by
    ext f
    simp only [mem_iInter]
    rfl
  rw [this]
  exact isClosed_biInter fun v _ => isClosed_eq (WeakDual.eval_continuous v) continuous_const

lemma ann_anti {T U : Set X} (h : T ⊆ U) : ann (𝕜 := 𝕜) U ≤ ann T :=
  fun _ hf v hv => hf v (h hv)

variable (𝕜) in
def Sset (i : (dens X).ord.ToType) : Set X :=
  closure (Submodule.span 𝕜 (seq 𝕜 X '' Iio i) : Set X)

lemma S_mono {i j : (dens X).ord.ToType} (h : i ≤ j) : Sset 𝕜 i ⊆ Sset 𝕜 j :=
  closure_mono (Submodule.span_mono (image_mono (Iio_subset_Iio h)))

lemma ann_ne (hinf : ¬ FiniteDimensional 𝕜 X) {i j : (dens X).ord.ToType} (h : i < j) :
    ann (𝕜 := 𝕜) (Sset 𝕜 i) ≠ ann (Sset 𝕜 j) := by
  intro heq
  let M := (Submodule.span 𝕜 (seq 𝕜 X '' Iio i)).topologicalClosure
  have hM : (M : Set X) = Sset 𝕜 i := Submodule.topologicalClosure_coe _
  obtain ⟨f, hf0, hfv⟩ := sep M (by rw [hM]; exact isClosed_closure) (seq 𝕜 X i)
    (by rw [← SetLike.mem_coe, hM]; exact seq_spec hinf i)
  have hfi : (StrongDual.toWeakDual f) ∈ ann (𝕜 := 𝕜) (Sset 𝕜 i) := by
    intro v hv
    exact hf0 v (by rw [← SetLike.mem_coe, hM]; exact hv)
  rw [heq] at hfi
  apply hfv
  exact hfi _ (subset_closure (Submodule.subset_span ⟨i, h, rfl⟩))

end OMA.X_mo_470722

open OMA.S_mo_470722 OMA.X_mo_470722 Cardinal Set in
theorem OMA.solution : type_of% @OMA.S_mo_470722.main := by
  intro 𝕜 _ X _ _ _ hinf
  let F : (dens X).ord.ToType → Submodule 𝕜 (WeakDual 𝕜 X) := fun i => ann (Sset 𝕜 i)
  have hinj : Function.Injective F := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact ann_ne hinf h hij
    · exact ann_ne hinf h hij.symm
  refine ⟨range F, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    rcases le_total i j with h | h
    · exact Or.inr (ann_anti (S_mono h))
    · exact Or.inl (ann_anti (S_mono h))
  · rintro _ ⟨i, rfl⟩
    exact ann_closed _
  · rw [mk_range_eq F hinj, mk_ord_toType]
