import OMAStatements.S_mo_393711

namespace OMA.P_mo_393711

open CategoryTheory CategoryTheory.Limits OMA.S_mo_393711
open scoped TensorProduct

universe u v w s t

private lemma push_single {K : Type u} [Field K] {S : Type v} {T : Type w}
    (f : S → T) (x : S) (a : K) :
    push (K := K) f (Finsupp.single x a) = Finsupp.single (f x) a := by
  simp [push, Finsupp.linearCombination_single]

private lemma push_comp {K : Type u} [Field K] {S : Type v} {T : Type w} {U : Type s}
    (g : T → U) (f : S → T) (w : S →₀ K) :
    push (K := K) g (push (K := K) f w) = push (K := K) (g ∘ f) w := by
  induction w using Finsupp.induction with
  | zero => simp
  | single_add x a w' _ _ ih =>
    simp [map_add, push_single, ih]

private lemma push_id {K : Type u} [Field K] {S : Type v} (w : S →₀ K) :
    push (K := K) id w = w := by
  induction w using Finsupp.induction with
  | zero => simp
  | single_add x a w' _ _ ih =>
    simp [map_add, push_single, ih]

private lemma push_apply_eq_sum {K : Type u} [Field K] {S : Type v} {T : Type w}
    [DecidableEq T] (f : S → T) (w : S →₀ K) (y : T) :
    push (K := K) f w y = ∑ x ∈ w.support.filter (fun x => f x = y), w x := by
  classical
  have h : push (K := K) f w = ∑ x ∈ w.support, Finsupp.single (f x) (w x) := by
    conv_lhs => rw [← Finsupp.sum_single w]
    rw [Finsupp.sum, map_sum]
    apply Finset.sum_congr rfl
    intro x _
    exact push_single f x (w x)
  rw [h, Finsupp.finset_sum_apply]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finsupp.single_apply]

private lemma support_push_subset {K : Type u} [Field K] {S : Type v} {T : Type w}
    [DecidableEq T] (f : S → T) (w : S →₀ K) :
    (push (K := K) f w).support ⊆ w.support.image f := by
  intro y hy
  rw [Finsupp.mem_support_iff, push_apply_eq_sum] at hy
  obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  rcases Finset.mem_filter.mp hx with ⟨hxw, hfx⟩
  exact Finset.mem_image.mpr ⟨x, hxw, hfx⟩

private lemma push_apply_of_injOn {K : Type u} [Field K] {S : Type v} {T : Type w}
    (f : S → T) (w : S →₀ K) (hinj : Set.InjOn f (w.support : Set S))
    {x : S} (hx : x ∈ w.support) :
    push (K := K) f w (f x) = w x := by
  classical
  rw [push_apply_eq_sum]
  have hfilt : w.support.filter (fun z => f z = f x) = {x} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hz, hfz⟩; exact hinj hz hx hfz
    · rintro rfl; exact ⟨hx, rfl⟩
  rw [hfilt, Finset.sum_singleton]

private lemma push_eq_of_injOn_union {K : Type u} [Field K] {S : Type v} {T : Type w}
    [DecidableEq S]
    (f : S → T) (w₁ w₂ : S →₀ K)
    (hinj : Set.InjOn f ((w₁.support ∪ w₂.support : Finset S) : Set S))
    (heq : push (K := K) f w₁ = push (K := K) f w₂) : w₁ = w₂ := by
  classical
  ext x
  by_cases hx : x ∈ w₁.support ∪ w₂.support
  · have h1 : push (K := K) f w₁ (f x) = w₁ x := by
      rw [push_apply_eq_sum]
      by_cases hx1 : x ∈ w₁.support
      · have hfilt : w₁.support.filter (fun z => f z = f x) = {x} := by
          ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨hz, hfz⟩ => hinj (Finset.mem_union_left _ hz) hx hfz,
            fun h => by subst h; exact ⟨hx1, rfl⟩⟩
        rw [hfilt, Finset.sum_singleton]
      · have hfilt : w₁.support.filter (fun z => f z = f x) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro z hz hfz
          exact hx1 ((hinj (Finset.mem_union_left _ hz) hx hfz) ▸ hz)
        rw [hfilt, Finset.sum_empty, Finsupp.notMem_support_iff.mp hx1]
    have h2 : push (K := K) f w₂ (f x) = w₂ x := by
      rw [push_apply_eq_sum]
      by_cases hx2 : x ∈ w₂.support
      · have hfilt : w₂.support.filter (fun z => f z = f x) = {x} := by
          ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨hz, hfz⟩ => hinj (Finset.mem_union_right _ hz) hx hfz,
            fun h => by subst h; exact ⟨hx2, rfl⟩⟩
        rw [hfilt, Finset.sum_singleton]
      · have hfilt : w₂.support.filter (fun z => f z = f x) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro z hz hfz
          exact hx2 ((hinj (Finset.mem_union_right _ hz) hx hfz) ▸ hz)
        rw [hfilt, Finset.sum_empty, Finsupp.notMem_support_iff.mp hx2]
    rw [← h1, ← h2, heq]
  · rw [Finset.mem_union, not_or] at hx
    rw [Finsupp.notMem_support_iff.mp hx.1, Finsupp.notMem_support_iff.mp hx.2]

private lemma augmentation_push {K : Type u} [Field K] {S : Type v} {T : Type w}
    (f : S → T) (w : S →₀ K) :
    augmentation K T (push (K := K) f w) = augmentation K S w := by
  induction w using Finsupp.induction with
  | zero => simp
  | single_add x a w' _ _ ih =>
    rw [map_add, map_add, map_add, ih, push_single]
    simp [augmentation, Finsupp.linearCombination_single]

private lemma diagonal_push {K : Type u} [Field K] {S : Type v} {T : Type w}
    (f : S → T) (w : S →₀ K) :
    diagonal K T (push (K := K) f w) =
      TensorProduct.map (push (K := K) f) (push (K := K) f) (diagonal K S w) := by
  induction w using Finsupp.induction with
  | zero => simp
  | single_add x a w' _ _ ih =>
    rw [map_add, map_add, map_add, map_add, ih, push_single]
    simp [diagonal, Finsupp.linearCombination_single, push_single]

private lemma exists_tensor_decomp {K : Type u} [Field K] {A : Type t} [AddCommGroup A] [Module K A]
    (x : A ⊗[K] A) :
    ∃ (m : ℕ) (u v : Fin m → A), x = ∑ r : Fin m, u r ⊗ₜ[K] v r := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | tmul a b => exact ⟨1, fun _ => a, fun _ => b, by simp⟩
  | add x y ihx ihy =>
    obtain ⟨m₁, u₁, v₁, rfl⟩ := ihx
    obtain ⟨m₂, u₂, v₂, rfl⟩ := ihy
    refine ⟨m₁ + m₂, Fin.append u₁ u₂, Fin.append v₁ v₂, ?_⟩
    rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]

private lemma support_card_le_of_diagonal {K : Type u} [Field K] {S : Type v}
    (w : S →₀ K) {m : ℕ} (u v : Fin m → (S →₀ K))
    (hdiag : diagonal K S w = ∑ r : Fin m, u r ⊗ₜ[K] v r) :
    w.support.card ≤ m := by
  classical
  let V : Submodule K (S →₀ K) := Submodule.span K (Set.range v)
  have hmem : ∀ x ∈ w.support, Finsupp.single x (1 : K) ∈ V := by
    intro x hx
    let L : (S →₀ K) ⊗[K] (S →₀ K) →ₗ[K] (S →₀ K) :=
      TensorProduct.lift
        { toFun := fun a => (a x) • LinearMap.id
          map_add' := fun a b => by ext z; simp [add_smul]
          map_smul' := fun c a => by ext z; simp [mul_smul] }
    have hL_diag : L (diagonal K S w) = (w x) • Finsupp.single x (1 : K) := by
      have hd : diagonal K S w = ∑ y ∈ w.support, (w y) • (Finsupp.single y (1 : K) ⊗ₜ[K] Finsupp.single y (1 : K)) := by
        conv_lhs => rw [← Finsupp.sum_single w]
        rw [Finsupp.sum, map_sum]
        apply Finset.sum_congr rfl
        intro y _
        simp [diagonal, Finsupp.linearCombination_single]
      rw [hd, map_sum]
      calc ∑ y ∈ w.support, L ((w y) • (Finsupp.single y (1 : K) ⊗ₜ[K] Finsupp.single y (1 : K)))
          = ∑ y ∈ w.support, (if y = x then (w y) • Finsupp.single y (1 : K) else 0) := by
              apply Finset.sum_congr rfl
              intro y _
              rw [map_smul]
              change (w y) • ((Finsupp.single y (1 : K) x) • Finsupp.single y (1 : K)) = _
              rw [Finsupp.single_apply]
              split_ifs <;> simp
        _ = (w x) • Finsupp.single x (1 : K) := by
              rw [Finset.sum_ite_eq']
              simp [hx]
    have hL_rhs : L (∑ r : Fin m, u r ⊗ₜ[K] v r) ∈ V := by
      rw [map_sum]
      apply Submodule.sum_mem
      intro r _
      change (u r x) • v r ∈ V
      exact Submodule.smul_mem V _ (Submodule.subset_span ⟨r, rfl⟩)
    rw [← hdiag, hL_diag] at hL_rhs
    have hwx : w x ≠ 0 := Finsupp.mem_support_iff.mp hx
    simpa [smul_smul, inv_mul_cancel₀ hwx] using Submodule.smul_mem V (w x)⁻¹ hL_rhs
  have hli : LinearIndependent K (fun x : w.support => (⟨Finsupp.single x.1 (1 : K), hmem x.1 x.2⟩ : V)) := by
    refine LinearIndependent.of_comp V.subtype ?_
    rw [linearIndependent_iff']
    intro s g hsum i hi
    have hev := congrArg (fun f : S →₀ K => f i.1) hsum
    rw [Finsupp.finset_sum_apply, Finsupp.coe_zero, Pi.zero_apply] at hev
    have hterm : ∑ j ∈ s, (Finsupp.single j.1 (g j)) i.1 = g i := by
      calc ∑ j ∈ s, (Finsupp.single j.1 (g j)) i.1
          = ∑ j ∈ s, if j = i then g j else 0 := by
              apply Finset.sum_congr rfl
              intro j _
              simp only [Finsupp.single_apply]
              by_cases hji : j = i
              · subst hji; simp
              · have hne : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
                simp [hji, hne]
        _ = g i := by rw [Finset.sum_ite_eq']; simp [hi]
    rw [← hterm]
    simpa [Finsupp.smul_single] using hev
  have hfin : Module.Finite K V := Module.Finite.span_of_finite K (Set.finite_range v)
  have hcard1 : w.support.card ≤ Module.finrank K V := by
    have := hli.fintype_card_le_finrank
    simpa using this
  have hcard2 : Module.finrank K V ≤ m := by
    have hle1 : Module.finrank K V ≤ (Set.range v).toFinset.card := by
      simpa using finrank_span_le_card (R := K) (Set.range v)
    have hsub : (Set.range v).toFinset ⊆ Finset.univ.image v := by
      intro x hx; simpa using hx
    exact hle1.trans ((Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp)))
  exact hcard1.trans hcard2

private lemma exists_cone_sep {I : Type v} [Category.{s} I] [IsFiltered I]
    {X : Iᵒᵖ ⥤ Type w} {c : Cone X} (hc : IsLimit c)
    (T : Finset c.pt) :
    ∃ k : Iᵒᵖ, Set.InjOn (c.π.app k) (T : Set c.pt) := by
  classical
  have hpair : ∀ x y : c.pt, x ≠ y → ∃ i : Iᵒᵖ, c.π.app i x ≠ c.π.app i y := by
    intro x y hne
    by_contra hall
    push Not at hall
    let cx : Cone X :=
      { pt := PUnit.{w + 1}
        π := { app := fun i => TypeCat.ofHom (fun _ => c.π.app i x)
               naturality := fun i j f => by
                 ext _; exact (ConcreteCategory.congr_hom (c.w f) x).symm } }
    have h1 : TypeCat.ofHom (fun _ : PUnit.{w + 1} => x) = hc.lift cx :=
      hc.uniq cx (TypeCat.ofHom (fun _ => x)) (fun i => by ext _; rfl)
    have h2 : TypeCat.ofHom (fun _ : PUnit.{w + 1} => y) = hc.lift cx :=
      hc.uniq cx (TypeCat.ofHom (fun _ => y)) (fun i => by ext _; exact (hall i).symm)
    exact hne (ConcreteCategory.congr_hom (h1.trans h2.symm) PUnit.unit)
  let pairs : Finset (c.pt × c.pt) := T.offDiag
  let idx : c.pt × c.pt → I := fun p =>
    if h : p.1 ≠ p.2 then (Classical.choose (hpair p.1 p.2 h)).unop else IsFiltered.nonempty.some
  let objs : Finset I := pairs.image idx
  have hsup : ∀ s : Finset I, ∃ m : I, ∀ i ∈ s, Nonempty (i ⟶ m) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨IsFiltered.nonempty.some, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | insert a s _ ih =>
      obtain ⟨m0, hm0⟩ := ih
      refine ⟨IsFiltered.max a m0, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact ⟨IsFiltered.leftToMax i m0⟩
      · obtain ⟨f⟩ := hm0 i his
        exact ⟨f ≫ IsFiltered.rightToMax a m0⟩
  obtain ⟨m, hm⟩ := hsup objs
  refine ⟨Opposite.op m, ?_⟩
  intro x hx y hy hxy
  by_contra hne
  have hmem : (x, y) ∈ pairs := Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩
  have hi_mem : idx (x, y) ∈ objs := Finset.mem_image.mpr ⟨(x, y), hmem, rfl⟩
  let i0 : Iᵒᵖ := Classical.choose (hpair x y hne)
  have hi0_ne : c.π.app i0 x ≠ c.π.app i0 y := Classical.choose_spec (hpair x y hne)
  have hidx_eq : idx (x, y) = i0.unop := by simp [idx, hne, i0]
  have hf_ne : Nonempty (i0.unop ⟶ m) := by rw [← hidx_eq]; exact hm (idx (x, y)) hi_mem
  obtain ⟨f⟩ := hf_ne
  have hnat_x : X.map f.op (c.π.app (Opposite.op m) x) = c.π.app i0 x :=
    ConcreteCategory.congr_hom (c.w f.op) x
  have hnat_y : X.map f.op (c.π.app (Opposite.op m) y) = c.π.app i0 y :=
    ConcreteCategory.congr_hom (c.w f.op) y
  apply hi0_ne
  rw [← hnat_x, ← hnat_y, hxy]

end OMA.P_mo_393711

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_393711.main := by
  classical
  intro K _ I _ _ X c hc A _ _ _ hcomm p hp hnat
  -- Step 1: Uniqueness helper: if push (c.π.app i) w₁ = push (c.π.app i) w₂ for all i, then w₁ = w₂
  have hinj_cone : ∀ w₁ w₂ : c.pt →₀ K,
      (∀ i : Iᵒᵖ, OMA.S_mo_393711.push (K := K) (c.π.app i) w₁ =
        OMA.S_mo_393711.push (K := K) (c.π.app i) w₂) → w₁ = w₂ := by
    intro w₁ w₂ hall
    obtain ⟨k, hk⟩ := OMA.P_mo_393711.exists_cone_sep hc (w₁.support ∪ w₂.support)
    exact OMA.P_mo_393711.push_eq_of_injOn_union (c.π.app k) w₁ w₂ hk (hall k)
  -- Step 2: For each a : A, construct qFun a : c.pt →₀ K lifting p · a
  have hex_lift : ∀ a : A, ∃ w : c.pt →₀ K,
      ∀ i : Iᵒᵖ, OMA.S_mo_393711.push (K := K) (c.π.app i) w = p i a := by
    intro a
    obtain ⟨m, u, v, hcomul⟩ := OMA.P_mo_393711.exists_tensor_decomp
      ((Coalgebra.comul : A →ₗ[K] A ⊗[K] A) a)
    have hcard_le : ∀ i : Iᵒᵖ, (p i a).support.card ≤ m := by
      intro i
      have hdiag : OMA.S_mo_393711.diagonal K (X.obj i) (p i a) =
          ∑ r : Fin m, (p i (u r)) ⊗ₜ[K] (p i (v r)) := by
        rw [(hp i).1 a, hcomul, map_sum]
        apply Finset.sum_congr rfl
        intro r _
        rfl
      exact OMA.P_mo_393711.support_card_le_of_diagonal (p i a) _ _ hdiag
    -- Maximize card (p i a).support over i : Iᵒᵖ
    let cards : Set ℕ := Set.range (fun i : Iᵒᵖ => (p i a).support.card)
    have hcards_ne : cards.Nonempty := ⟨(p (Opposite.op IsFiltered.nonempty.some) a).support.card,
      ⟨Opposite.op IsFiltered.nonempty.some, rfl⟩⟩
    have hcards_bdd : BddAbove cards := ⟨m, by rintro _ ⟨i, rfl⟩; exact hcard_le i⟩
    have hmax_mem : sSup cards ∈ cards := Nat.sSup_mem hcards_ne hcards_bdd
    obtain ⟨i0, hi0_eq⟩ := hmax_mem
    have hi0_eq' : (p i0 a).support.card = sSup cards := hi0_eq
    have hi0_max : ∀ i : Iᵒᵖ, (p i a).support.card ≤ (p i0 a).support.card := by
      intro i
      rw [hi0_eq']
      exact le_csSup hcards_bdd ⟨i, rfl⟩
    -- For any f : k ⟶ i0, X.map f maps (p k a).support bijectively onto (p i0 a).support preserving values
    have hbij : ∀ {k : Iᵒᵖ} (f : k ⟶ i0),
        (p k a).support.image (X.map f) = (p i0 a).support ∧
        Set.InjOn (X.map f) ((p k a).support : Set (X.obj k)) ∧
        ∀ x ∈ (p k a).support, p k a x = p i0 a (X.map f x) := by
      intro k f
      have hpush : OMA.S_mo_393711.push (K := K) (X.map f) (p k a) = p i0 a := by
        have := LinearMap.congr_fun (hnat f) a
        simpa using this
      have hsub : (p i0 a).support ⊆ (p k a).support.image (X.map f) := by
        rw [← hpush]
        exact OMA.P_mo_393711.support_push_subset (X.map f) (p k a)
      have hle1 : (p i0 a).support.card ≤ ((p k a).support.image (X.map f)).card :=
        Finset.card_le_card hsub
      have hle2 : ((p k a).support.image (X.map f)).card ≤ (p k a).support.card :=
        Finset.card_image_le
      have hle3 : (p k a).support.card ≤ (p i0 a).support.card := hi0_max k
      have heq_im : (p k a).support.image (X.map f) = (p i0 a).support :=
        (Finset.eq_of_subset_of_card_le hsub (hle2.trans hle3)).symm
      have hinj : Set.InjOn (X.map f) ((p k a).support : Set (X.obj k)) :=
        Finset.card_image_iff.mp (le_antisymm hle2 (hle3.trans hle1))
      refine ⟨heq_im, hinj, ?_⟩
      intro x hx
      rw [← hpush]
      exact (OMA.P_mo_393711.push_apply_of_injOn (X.map f) (p k a) hinj hx).symm
    -- For each x0 ∈ (p i0 a).support and any k with f : k ⟶ i0, unique preimage in (p k a).support
    have hex_uniq : ∀ (x0 : X.obj i0), x0 ∈ (p i0 a).support →
        ∀ (k : Iᵒᵖ) (f : k ⟶ i0), ∃! y : X.obj k, y ∈ (p k a).support ∧ X.map f y = x0 := by
      intro x0 hx0 k f
      obtain ⟨him, hinj, _⟩ := hbij f
      rw [← him] at hx0
      obtain ⟨y, hy, hfy⟩ := Finset.mem_image.mp hx0
      exact ⟨y, ⟨hy, hfy⟩, fun z ⟨hz, hfz⟩ => hinj hz hy (hfz.trans hfy.symm)⟩
    -- Define cone lift for each x0 ∈ (p i0 a).support
    let liftCone : (x0 : X.obj i0) → x0 ∈ (p i0 a).support → Cone X := fun x0 hx0 =>
      let coord : (j : Iᵒᵖ) → X.obj j := fun j =>
        let k : Iᵒᵖ := Opposite.op (IsFiltered.max i0.unop j.unop)
        let f : k ⟶ i0 := (IsFiltered.leftToMax i0.unop j.unop).op
        let g : k ⟶ j := (IsFiltered.rightToMax i0.unop j.unop).op
        X.map g (Classical.choose (hex_uniq x0 hx0 k f))
      have hcoord_eq : ∀ (j : Iᵒᵖ) (k : Iᵒᵖ) (f : k ⟶ i0) (g : k ⟶ j) (y : X.obj k),
          y ∈ (p k a).support → X.map f y = x0 → X.map g y = coord j := by
        intro j k f g y hy hfy
        let k1 : Iᵒᵖ := Opposite.op (IsFiltered.max i0.unop j.unop)
        let f1 : k1 ⟶ i0 := (IsFiltered.leftToMax i0.unop j.unop).op
        let g1 : k1 ⟶ j := (IsFiltered.rightToMax i0.unop j.unop).op
        let y1 : X.obj k1 := Classical.choose (hex_uniq x0 hx0 k1 f1)
        have hy1 : y1 ∈ (p k1 a).support ∧ X.map f1 y1 = x0 :=
          (Classical.choose_spec (hex_uniq x0 hx0 k1 f1)).1
        -- Pick common refinement ℓ with morphisms to k and k1 equalizing f, f1 and g, g1
        let m0 : I := IsFiltered.max k.unop k1.unop
        let u0 : k.unop ⟶ m0 := IsFiltered.leftToMax k.unop k1.unop
        let v0 : k1.unop ⟶ m0 := IsFiltered.rightToMax k.unop k1.unop
        -- Equalize f.unop ≫ u0 and f1.unop ≫ v0
        let m1 : I := IsFiltered.coeq (f.unop ≫ u0) (f1.unop ≫ v0)
        let e1 : m0 ⟶ m1 := IsFiltered.coeqHom (f.unop ≫ u0) (f1.unop ≫ v0)
        have he1 : f.unop ≫ (u0 ≫ e1) = f1.unop ≫ (v0 ≫ e1) := by
          simpa [Category.assoc] using IsFiltered.coeq_condition (f.unop ≫ u0) (f1.unop ≫ v0)
        -- Equalize g.unop ≫ u0 ≫ e1 and g1.unop ≫ v0 ≫ e1
        let m2 : I := IsFiltered.coeq (g.unop ≫ u0 ≫ e1) (g1.unop ≫ v0 ≫ e1)
        let e2 : m1 ⟶ m2 := IsFiltered.coeqHom (g.unop ≫ u0 ≫ e1) (g1.unop ≫ v0 ≫ e1)
        let ℓ : Iᵒᵖ := Opposite.op m2
        let u : ℓ ⟶ k := (u0 ≫ e1 ≫ e2).op
        let v : ℓ ⟶ k1 := (v0 ≫ e1 ≫ e2).op
        have huf : u ≫ f = v ≫ f1 := by
          apply Quiver.Hom.unop_inj
          simp [u, v, ← Category.assoc]
          have := congrArg (· ≫ e2) he1
          simpa [Category.assoc] using this
        have hug : u ≫ g = v ≫ g1 := by
          apply Quiver.Hom.unop_inj
          simpa [u, v, Category.assoc] using
            IsFiltered.coeq_condition (g.unop ≫ u0 ≫ e1) (g1.unop ≫ v0 ≫ e1)
        obtain ⟨z, ⟨hz, hfz⟩, _⟩ := hex_uniq x0 hx0 ℓ (u ≫ f)
        have huz_supp : X.map u z ∈ (p k a).support := by
          have hpush : OMA.S_mo_393711.push (K := K) (X.map u) (p ℓ a) = p k a := by
            have := LinearMap.congr_fun (hnat u) a; simpa using this
          have hinj_u : Set.InjOn (X.map u) ((p ℓ a).support : Set (X.obj ℓ)) := by
            intro z₁ hz₁ z₂ hz₂ hu12
            apply (hbij (u ≫ f)).2.1 hz₁ hz₂
            simp only [Functor.map_comp, types_comp_apply, hu12]
          rw [← hpush, Finsupp.mem_support_iff,
            OMA.P_mo_393711.push_apply_of_injOn (X.map u) (p ℓ a) hinj_u hz]
          exact Finsupp.mem_support_iff.mp hz
        have hvz_supp : X.map v z ∈ (p k1 a).support := by
          have hpush : OMA.S_mo_393711.push (K := K) (X.map v) (p ℓ a) = p k1 a := by
            have := LinearMap.congr_fun (hnat v) a; simpa using this
          have hinj_v : Set.InjOn (X.map v) ((p ℓ a).support : Set (X.obj ℓ)) := by
            intro z₁ hz₁ z₂ hz₂ hv12
            apply (hbij (v ≫ f1)).2.1 hz₁ hz₂
            simp only [Functor.map_comp, types_comp_apply, hv12]
          rw [← hpush, Finsupp.mem_support_iff,
            OMA.P_mo_393711.push_apply_of_injOn (X.map v) (p ℓ a) hinj_v hz]
          exact Finsupp.mem_support_iff.mp hz
        have huy : X.map u z = y := (hbij f).2.1 huz_supp hy (by
          have : X.map f (X.map u z) = X.map (u ≫ f) z := by simp
          rw [this, hfz, hfy])
        have hvy : X.map v z = y1 := (hbij f1).2.1 hvz_supp hy1.1 (by
          have : X.map f1 (X.map v z) = X.map (v ≫ f1) z := by simp
          rw [this, ← huf, hfz, hy1.2])
        calc X.map g y = X.map g (X.map u z) := by rw [huy]
          _ = X.map (u ≫ g) z := by simp
          _ = X.map (v ≫ g1) z := by rw [hug]
          _ = X.map g1 (X.map v z) := by simp
          _ = X.map g1 y1 := by rw [hvy]
      { pt := PUnit.{_}
        π := { app := fun j => TypeCat.ofHom (fun _ => coord j)
               naturality := fun j₁ j₂ h => by
                 ext _
                 dsimp
                 let k : Iᵒᵖ := Opposite.op (IsFiltered.max i0.unop j₁.unop)
                 let f : k ⟶ i0 := (IsFiltered.leftToMax i0.unop j₁.unop).op
                 let g : k ⟶ j₁ := (IsFiltered.rightToMax i0.unop j₁.unop).op
                 let y : X.obj k := Classical.choose (hex_uniq x0 hx0 k f)
                 have hy := (Classical.choose_spec (hex_uniq x0 hx0 k f)).1
                 have hstep : X.map h (coord j₁) = X.map (g ≫ h) y := by simp [coord, k, f, g, y]
                 rw [hstep]
                 exact (hcoord_eq j₂ k f (g ≫ h) y hy.1 hy.2).symm } }
    let liftPt : (x0 : X.obj i0) → x0 ∈ (p i0 a).support → c.pt := fun x0 hx0 =>
      hc.lift (liftCone x0 hx0) PUnit.unit
    have hlift_app : ∀ (x0 : X.obj i0) (hx0 : x0 ∈ (p i0 a).support)
        (j : Iᵒᵖ) (k : Iᵒᵖ) (f : k ⟶ i0) (g : k ⟶ j) (y : X.obj k),
        y ∈ (p k a).support → X.map f y = x0 → c.π.app j (liftPt x0 hx0) = X.map g y := by
      intro x0 hx0 j k f g y hy hfy
      have hfac : c.π.app j (liftPt x0 hx0) =
          X.map (IsFiltered.rightToMax i0.unop j.unop).op
            (Classical.choose (hex_uniq x0 hx0 (Opposite.op (IsFiltered.max i0.unop j.unop))
              (IsFiltered.leftToMax i0.unop j.unop).op)) :=
        ConcreteCategory.congr_hom (hc.fac (liftCone x0 hx0) j) PUnit.unit
      rw [hfac]
      -- Same filtered-equalizer check as above:
      let k1 : Iᵒᵖ := Opposite.op (IsFiltered.max i0.unop j.unop)
      let f1 : k1 ⟶ i0 := (IsFiltered.leftToMax i0.unop j.unop).op
      let g1 : k1 ⟶ j := (IsFiltered.rightToMax i0.unop j.unop).op
      let y1 : X.obj k1 := Classical.choose (hex_uniq x0 hx0 k1 f1)
      have hy1 := (Classical.choose_spec (hex_uniq x0 hx0 k1 f1)).1
      let m0 : I := IsFiltered.max k.unop k1.unop
      let u0 : k.unop ⟶ m0 := IsFiltered.leftToMax k.unop k1.unop
      let v0 : k1.unop ⟶ m0 := IsFiltered.rightToMax k.unop k1.unop
      let m1 : I := IsFiltered.coeq (f.unop ≫ u0) (f1.unop ≫ v0)
      let e1 : m0 ⟶ m1 := IsFiltered.coeqHom (f.unop ≫ u0) (f1.unop ≫ v0)
      have he1 : f.unop ≫ (u0 ≫ e1) = f1.unop ≫ (v0 ≫ e1) := by
        simpa [Category.assoc] using IsFiltered.coeq_condition (f.unop ≫ u0) (f1.unop ≫ v0)
      let m2 : I := IsFiltered.coeq (g.unop ≫ u0 ≫ e1) (g1.unop ≫ v0 ≫ e1)
      let e2 : m1 ⟶ m2 := IsFiltered.coeqHom (g.unop ≫ u0 ≫ e1) (g1.unop ≫ v0 ≫ e1)
      let ℓ : Iᵒᵖ := Opposite.op m2
      let u : ℓ ⟶ k := (u0 ≫ e1 ≫ e2).op
      let v : ℓ ⟶ k1 := (v0 ≫ e1 ≫ e2).op
      have huf : u ≫ f = v ≫ f1 := by
        apply Quiver.Hom.unop_inj
        simp [u, v, ← Category.assoc]
        have := congrArg (· ≫ e2) he1
        simpa [Category.assoc] using this
      have hug : u ≫ g = v ≫ g1 := by
        apply Quiver.Hom.unop_inj
        simpa [u, v, Category.assoc] using
          IsFiltered.coeq_condition (g.unop ≫ u0 ≫ e1) (g1.unop ≫ v0 ≫ e1)
      obtain ⟨z, ⟨hz, hfz⟩, _⟩ := hex_uniq x0 hx0 ℓ (u ≫ f)
      have huz_supp : X.map u z ∈ (p k a).support := by
        have hpush : OMA.S_mo_393711.push (K := K) (X.map u) (p ℓ a) = p k a := by
          have := LinearMap.congr_fun (hnat u) a; simpa using this
        have hinj_u : Set.InjOn (X.map u) ((p ℓ a).support : Set (X.obj ℓ)) := by
          intro z₁ hz₁ z₂ hz₂ hu12
          apply (hbij (u ≫ f)).2.1 hz₁ hz₂
          simp only [Functor.map_comp, types_comp_apply, hu12]
        rw [← hpush, Finsupp.mem_support_iff,
          OMA.P_mo_393711.push_apply_of_injOn (X.map u) (p ℓ a) hinj_u hz]
        exact Finsupp.mem_support_iff.mp hz
      have hvz_supp : X.map v z ∈ (p k1 a).support := by
        have hpush : OMA.S_mo_393711.push (K := K) (X.map v) (p ℓ a) = p k1 a := by
          have := LinearMap.congr_fun (hnat v) a; simpa using this
        have hinj_v : Set.InjOn (X.map v) ((p ℓ a).support : Set (X.obj ℓ)) := by
          intro z₁ hz₁ z₂ hz₂ hv12
          apply (hbij (v ≫ f1)).2.1 hz₁ hz₂
          simp only [Functor.map_comp, types_comp_apply, hv12]
        rw [← hpush, Finsupp.mem_support_iff,
          OMA.P_mo_393711.push_apply_of_injOn (X.map v) (p ℓ a) hinj_v hz]
        exact Finsupp.mem_support_iff.mp hz
      have huy : X.map u z = y := (hbij f).2.1 huz_supp hy (by
        have : X.map f (X.map u z) = X.map (u ≫ f) z := by simp
        rw [this, hfz, hfy])
      have hvy : X.map v z = y1 := (hbij f1).2.1 hvz_supp hy1.1 (by
        have : X.map f1 (X.map v z) = X.map (v ≫ f1) z := by simp
        rw [this, ← huf, hfz, hy1.2])
      calc X.map g1 y1 = X.map g1 (X.map v z) := by rw [hvy]
        _ = X.map (v ≫ g1) z := by simp
        _ = X.map (u ≫ g) z := by rw [hug]
        _ = X.map g (X.map u z) := by simp
        _ = X.map g y := by rw [huy]
    let w : c.pt →₀ K :=
      ∑ x0 ∈ (p i0 a).support.attach, Finsupp.single (liftPt x0.1 x0.2) (p i0 a x0.1)
    refine ⟨w, ?_⟩
    intro j
    let k : Iᵒᵖ := Opposite.op (IsFiltered.max i0.unop j.unop)
    let f : k ⟶ i0 := (IsFiltered.leftToMax i0.unop j.unop).op
    let g : k ⟶ j := (IsFiltered.rightToMax i0.unop j.unop).op
    obtain ⟨him, hinj, hval⟩ := hbij f
    have hpush_g : OMA.S_mo_393711.push (K := K) (X.map g) (p k a) = p j a := by
      have := LinearMap.congr_fun (hnat g) a; simpa using this
    rw [← hpush_g]
    dsimp [w]
    rw [map_sum]
    have hpk_sum : OMA.S_mo_393711.push (K := K) (X.map g) (p k a) =
        ∑ y ∈ (p k a).support, Finsupp.single (X.map g y) (p k a y) := by
      conv_lhs => rw [← Finsupp.sum_single (p k a)]
      rw [Finsupp.sum, map_sum]
      apply Finset.sum_congr rfl
      intro y _
      exact OMA.P_mo_393711.push_single (X.map g) y (p k a y)
    rw [hpk_sum]
    refine Finset.sum_bij (fun x0 _ => Classical.choose (hex_uniq x0.1 x0.2 k f)) ?_ ?_ ?_ ?_
    · intro x0 _
      exact (Classical.choose_spec (hex_uniq x0.1 x0.2 k f)).1.1
    · intro x₁ _ x₂ _ heq
      apply Subtype.ext
      have h1 := (Classical.choose_spec (hex_uniq x₁.1 x₁.2 k f)).1.2
      have h2 := (Classical.choose_spec (hex_uniq x₂.1 x₂.2 k f)).1.2
      rw [← h1, heq, h2]
    · intro y hy
      have hfy : X.map f y ∈ (p i0 a).support := by rw [← him]; exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
      refine ⟨⟨X.map f y, hfy⟩, Finset.mem_attach _ _, ?_⟩
      exact ((Classical.choose_spec (hex_uniq (X.map f y) hfy k f)).2 y ⟨hy, rfl⟩).symm
    · intro x0 _
      have hy := (Classical.choose_spec (hex_uniq x0.1 x0.2 k f)).1
      rw [OMA.P_mo_393711.push_single]
      rw [hlift_app x0.1 x0.2 j k f g _ hy.1 hy.2]
      rw [hval _ hy.1, hy.2]
  -- Step 3: Assemble q : A →ₗ[K] (c.pt →₀ K)
  let qFun : A → (c.pt →₀ K) := fun a => Classical.choose (hex_lift a)
  have hqFun : ∀ (i : Iᵒᵖ) (a : A),
      OMA.S_mo_393711.push (K := K) (c.π.app i) (qFun a) = p i a :=
    fun i a => Classical.choose_spec (hex_lift a) i
  let q : A →ₗ[K] (c.pt →₀ K) :=
    { toFun := qFun
      map_add' := fun a b => hinj_cone _ _ (fun i => by simp [map_add, hqFun])
      map_smul' := fun r a => hinj_cone _ _ (fun i => by simp [map_smul, hqFun]) }
  have hq_nat : ∀ i : Iᵒᵖ,
      (OMA.S_mo_393711.push (K := K) (fun x : c.pt => c.π.app i x)).comp q = p i := by
    intro i; apply LinearMap.ext; intro a; exact hqFun i a
  have hq_free : OMA.S_mo_393711.IsMapToFree q := by
    constructor
    · intro a
      obtain ⟨m, u, v, hcomul⟩ := OMA.P_mo_393711.exists_tensor_decomp
        ((Coalgebra.comul : A →ₗ[K] A ⊗[K] A) a)
      let T : Finset c.pt := (q a).support ∪
        Finset.univ.biUnion (fun r : Fin m => (q (u r)).support ∪ (q (v r)).support)
      obtain ⟨k, hk⟩ := OMA.P_mo_393711.exists_cone_sep hc T
      -- Since c.π.app k is injective on T, build a left inverse g : X.obj k → c.pt on T
      by_cases hT : T.Nonempty
      · obtain ⟨x_def, _⟩ := hT
        let g : X.obj k → c.pt := fun y =>
          if h : ∃ x ∈ T, c.π.app k x = y then Classical.choose h else x_def
        have hgf : ∀ x ∈ T, g (c.π.app k x) = x := by
          intro x hx
          have hex : ∃ z ∈ T, c.π.app k z = c.π.app k x := ⟨x, hx, rfl⟩
          simp only [g, hex, ↓reduceDIte]
          have hspec := Classical.choose_spec hex
          exact hk hspec.1 hx hspec.2
        have hpush_id_T : ∀ w : c.pt →₀ K, w.support ⊆ T →
            OMA.S_mo_393711.push (K := K) g (OMA.S_mo_393711.push (K := K) (c.π.app k) w) = w := by
          intro w hw
          rw [OMA.P_mo_393711.push_comp]
          conv_rhs => rw [← Finsupp.sum_single w]
          conv_lhs => rw [← Finsupp.sum_single w]
          rw [Finsupp.sum, map_sum]
          apply Finset.sum_congr rfl
          intro x hx
          rw [OMA.P_mo_393711.push_single]
          simp [hgf x (hw hx)]
        have hpush_diag :
            TensorProduct.map (OMA.S_mo_393711.push (K := K) (c.π.app k))
              (OMA.S_mo_393711.push (K := K) (c.π.app k)) (OMA.S_mo_393711.diagonal K c.pt (q a)) =
            TensorProduct.map (OMA.S_mo_393711.push (K := K) (c.π.app k))
              (OMA.S_mo_393711.push (K := K) (c.π.app k))
              (TensorProduct.map q q ((Coalgebra.comul : A →ₗ[K] A ⊗[K] A) a)) := by
          have hqa_k : OMA.S_mo_393711.push (K := K) (fun x : c.pt => c.π.app k x) (q a) = p k a :=
            hqFun k a
          rw [← OMA.P_mo_393711.diagonal_push (fun x : c.pt => c.π.app k x), hqa_k, (hp k).1 a,
            hcomul, map_sum, map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro r _
          simp only [TensorProduct.map_tmul]
          change p k (u r) ⊗ₜ[K] p k (v r) =
            OMA.S_mo_393711.push (K := K) (c.π.app k) (qFun (u r)) ⊗ₜ[K]
            OMA.S_mo_393711.push (K := K) (c.π.app k) (qFun (v r))
          rw [hqFun, hqFun]
        have hback := congrArg (TensorProduct.map (OMA.S_mo_393711.push (K := K) g)
          (OMA.S_mo_393711.push (K := K) g)) hpush_diag
        have hlhs : TensorProduct.map (OMA.S_mo_393711.push (K := K) g) (OMA.S_mo_393711.push (K := K) g)
            (TensorProduct.map (OMA.S_mo_393711.push (K := K) (c.π.app k))
              (OMA.S_mo_393711.push (K := K) (c.π.app k)) (OMA.S_mo_393711.diagonal K c.pt (q a))) =
            OMA.S_mo_393711.diagonal K c.pt (q a) := by
          rw [← OMA.P_mo_393711.diagonal_push (fun x : c.pt => c.π.app k x),
            ← OMA.P_mo_393711.diagonal_push g,
            hpush_id_T (q a) Finset.subset_union_left]
        have hrhs : TensorProduct.map (OMA.S_mo_393711.push (K := K) g) (OMA.S_mo_393711.push (K := K) g)
            (TensorProduct.map (OMA.S_mo_393711.push (K := K) (c.π.app k))
              (OMA.S_mo_393711.push (K := K) (c.π.app k))
              (TensorProduct.map q q ((Coalgebra.comul : A →ₗ[K] A ⊗[K] A) a))) =
            TensorProduct.map q q ((Coalgebra.comul : A →ₗ[K] A ⊗[K] A) a) := by
          rw [hcomul, map_sum, map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro r _
          simp only [TensorProduct.map_tmul]
          have h1 : (q (u r)).support ⊆ T := by
            intro x hx
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_union_left _ hx⟩)
          have h2 : (q (v r)).support ⊆ T := by
            intro x hx
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_union_right _ hx⟩)
          rw [hpush_id_T (q (u r)) h1, hpush_id_T (q (v r)) h2]
        rw [hlhs, hrhs] at hback
        exact hback
      · rw [Finset.not_nonempty_iff_eq_empty] at hT
        have hqa0 : q a = 0 := by
          rw [← Finsupp.support_eq_empty]
          exact Finset.subset_empty.mp (hT ▸ Finset.subset_union_left)
        have hqu0 : ∀ r : Fin m, q (u r) = 0 := by
          intro r
          rw [← Finsupp.support_eq_empty]
          apply Finset.subset_empty.mp
          intro x hx
          rw [← hT]
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_union_left _ hx⟩)
        rw [hqa0, map_zero, hcomul, map_sum]
        symm; apply Finset.sum_eq_zero
        intro r _; simp [hqu0 r]
    · intro a
      let i0 : Iᵒᵖ := Opposite.op IsFiltered.nonempty.some
      have hqa_i0 : OMA.S_mo_393711.push (K := K) (fun x : c.pt => c.π.app i0 x) (q a) = p i0 a :=
        hqFun i0 a
      rw [← OMA.P_mo_393711.augmentation_push (fun x : c.pt => c.π.app i0 x), hqa_i0, (hp i0).2 a]
  refine ⟨q, ⟨hq_free, hq_nat⟩, ?_⟩
  intro q' ⟨_, hq'_nat⟩
  ext a
  have heq : q' a = q a := hinj_cone (q' a) (q a) (fun i => by
    have h1 := LinearMap.congr_fun (hq'_nat i) a
    have h2 := LinearMap.congr_fun (hq_nat i) a
    exact h1.trans h2.symm)
  exact congrFun (congrArg DFunLike.coe heq) _
