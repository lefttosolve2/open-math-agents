import OMAStatements.S_mo_337847

/-!
Disproof of the Lebesgue density property for Banach measures on `ℝ²`.
-/

namespace MO337847

open OMA.S_mo_337847

section Step1

structure BddFun (G : Type*) where
  toFun : G → ℝ
  bdd : ∃ C : ℝ, ∀ g : G, |toFun g| ≤ C

namespace BddFun

variable {G : Type*}

lemma ext {f₁ f₂ : BddFun G} (h : ∀ g, f₁.toFun g = f₂.toFun g) : f₁ = f₂ := by
  cases f₁; cases f₂; simp only [mk.injEq]; exact funext h

instance : Zero (BddFun G) := ⟨⟨0, ⟨0, fun _ => by simp⟩⟩⟩

instance : One (BddFun G) := ⟨⟨1, ⟨1, fun _ => by simp⟩⟩⟩

instance : Add (BddFun G) :=
  ⟨fun f₁ f₂ => ⟨f₁.toFun + f₂.toFun, by
    obtain ⟨C₁, h₁⟩ := f₁.bdd
    obtain ⟨C₂, h₂⟩ := f₂.bdd
    exact ⟨C₁ + C₂, fun g => (abs_add_le _ _).trans (add_le_add (h₁ g) (h₂ g))⟩⟩⟩

instance : Neg (BddFun G) :=
  ⟨fun f => ⟨-f.toFun, by
    obtain ⟨C, h⟩ := f.bdd
    exact ⟨C, fun g => by simpa using h g⟩⟩⟩

instance : Sub (BddFun G) :=
  ⟨fun f₁ f₂ => ⟨f₁.toFun - f₂.toFun, by
    obtain ⟨C₁, h₁⟩ := f₁.bdd
    obtain ⟨C₂, h₂⟩ := f₂.bdd
    exact ⟨C₁ + C₂, fun g => (abs_sub _ _).trans (add_le_add (h₁ g) (h₂ g))⟩⟩⟩

instance : SMul ℝ (BddFun G) :=
  ⟨fun c f => ⟨c • f.toFun, by
    obtain ⟨C, h⟩ := f.bdd
    exact ⟨|c| * C, fun g => by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (h g) (abs_nonneg c)⟩⟩⟩

@[simp] lemma zero_apply (g : G) : (0 : BddFun G).toFun g = 0 := rfl
@[simp] lemma one_apply (g : G) : (1 : BddFun G).toFun g = 1 := rfl
@[simp] lemma add_apply (f₁ f₂ : BddFun G) (g : G) :
    (f₁ + f₂).toFun g = f₁.toFun g + f₂.toFun g := rfl
@[simp] lemma neg_apply (f : BddFun G) (g : G) : (-f).toFun g = -f.toFun g := rfl
@[simp] lemma sub_apply (f₁ f₂ : BddFun G) (g : G) :
    (f₁ - f₂).toFun g = f₁.toFun g - f₂.toFun g := rfl
@[simp] lemma smul_apply (c : ℝ) (f : BddFun G) (g : G) :
    (c • f).toFun g = c * f.toFun g := rfl

instance : AddCommGroup (BddFun G) where
  add_assoc a b c := BddFun.ext fun g => by simp [add_assoc]
  zero_add a := BddFun.ext fun g => by simp
  add_zero a := BddFun.ext fun g => by simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := BddFun.ext fun g => by simp
  add_comm a b := BddFun.ext fun g => by simp [add_comm]
  sub_eq_add_neg a b := BddFun.ext fun g => by simp [sub_eq_add_neg]

instance : Module ℝ (BddFun G) where
  one_smul a := BddFun.ext fun g => by simp
  mul_smul c d a := BddFun.ext fun g => by simp [mul_assoc]
  smul_zero c := BddFun.ext fun g => by simp
  smul_add c a b := BddFun.ext fun g => by simp [mul_add]
  add_smul c d a := BddFun.ext fun g => by simp [add_mul]
  zero_smul a := BddFun.ext fun g => by simp

def leftTranslate [Mul G] (h : G) : BddFun G →ₗ[ℝ] BddFun G where
  toFun f := ⟨fun g => f.toFun (h * g), by
    obtain ⟨C, hC⟩ := f.bdd
    exact ⟨C, fun g => hC (h * g)⟩⟩
  map_add' _ _ := BddFun.ext fun g => rfl
  map_smul' _ _ := BddFun.ext fun g => rfl

@[simp] lemma leftTranslate_apply [Mul G] (h : G) (f : BddFun G) (g : G) :
    (leftTranslate h f).toFun g = f.toFun (h * g) := rfl

end BddFun

structure LeftInvariantMean (G : Type*) [Group G] where
  toLinearMap : BddFun G →ₗ[ℝ] ℝ
  map_one : toLinearMap 1 = 1
  map_nonneg : ∀ f : BddFun G, (∀ g : G, 0 ≤ f.toFun g) → 0 ≤ toLinearMap f
  map_leftTranslate : ∀ (h : G) (f : BddFun G),
    toLinearMap (BddFun.leftTranslate h f) = toLinearMap f

lemma LeftInvariantMean.map_le_of_le {G : Type*} [Group G] (m : LeftInvariantMean G)
    {f₁ f₂ : BddFun G} (h : ∀ g, f₁.toFun g ≤ f₂.toFun g) :
    m.toLinearMap f₁ ≤ m.toLinearMap f₂ := by
  have hdiff := m.map_nonneg (f₂ - f₁) fun g => sub_nonneg.mpr (h g)
  rw [map_sub, sub_nonneg] at hdiff
  exact hdiff

lemma LeftInvariantMean.abs_map_le {G : Type*} [Group G] (m : LeftInvariantMean G)
    {f : BddFun G} {C : ℝ} (hC : ∀ g, |f.toFun g| ≤ C) :
    |m.toLinearMap f| ≤ C := by
  have hle : m.toLinearMap f ≤ C := by
    have h1 := m.map_le_of_le (f₁ := f) (f₂ := C • (1 : BddFun G)) fun g => by
      simpa using (abs_le.mp (hC g)).2
    simpa [map_smul, m.map_one] using h1
  have hge : -C ≤ m.toLinearMap f := by
    have h1 := m.map_le_of_le (f₁ := (-C) • (1 : BddFun G)) (f₂ := f) fun g => by
      simpa using (abs_le.mp (hC g)).1
    simpa [map_smul, m.map_one] using h1
  exact abs_le.mpr ⟨hge, hle⟩

section CommGroupMean

noncomputable def avgMultiset {H : Type*} [CommGroup H] (M : Multiset H) (f : BddFun H)
    (x : H) : ℝ :=
  (M.map (fun g => f.toFun (g * x))).sum / (M.card : ℝ)

noncomputable def supAvg {H : Type*} [CommGroup H] (M : Multiset H) (f : BddFun H) : ℝ :=
  sSup (Set.range (avgMultiset M f))

noncomputable def banachSublinear {H : Type*} [CommGroup H] (f : BddFun H) : ℝ :=
  sInf { r : ℝ | ∃ M : Multiset H, M ≠ 0 ∧ r = supAvg M f }

lemma avgMultiset_le {H : Type*} [CommGroup H] {M : Multiset H} (hM : M ≠ 0)
    {f : BddFun H} {C : ℝ} (hf : ∀ g, f.toFun g ≤ C) (x : H) :
    avgMultiset M f x ≤ C := by
  unfold avgMultiset
  have hpos : (0 : ℝ) < M.card := Nat.cast_pos.mpr (Multiset.card_pos.mpr hM)
  rw [div_le_iff₀ hpos]
  calc (M.map (fun g => f.toFun (g * x))).sum
      ≤ (M.map (fun _ => C)).sum := Multiset.sum_map_le_sum_map _ _ fun g _ => hf (g * x)
    _ = C * M.card := by simp [mul_comm]

lemma le_avgMultiset {H : Type*} [CommGroup H] {M : Multiset H} (hM : M ≠ 0)
    {f : BddFun H} {C : ℝ} (hf : ∀ g, C ≤ f.toFun g) (x : H) :
    C ≤ avgMultiset M f x := by
  unfold avgMultiset
  have hpos : (0 : ℝ) < M.card := Nat.cast_pos.mpr (Multiset.card_pos.mpr hM)
  rw [le_div_iff₀ hpos]
  calc C * M.card
      = (M.map (fun _ => C)).sum := by simp [mul_comm]
    _ ≤ (M.map (fun g => f.toFun (g * x))).sum :=
        Multiset.sum_map_le_sum_map _ _ fun g _ => hf (g * x)

lemma supAvg_le {H : Type*} [CommGroup H] {M : Multiset H} (hM : M ≠ 0)
    {f : BddFun H} {C : ℝ} (hf : ∀ g, f.toFun g ≤ C) :
    supAvg M f ≤ C := by
  unfold supAvg
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x, rfl⟩
  exact avgMultiset_le hM hf x

lemma le_supAvg {H : Type*} [CommGroup H] {M : Multiset H} (hM : M ≠ 0)
    {f : BddFun H} {C : ℝ} (hf : ∀ g, C ≤ f.toFun g) :
    C ≤ supAvg M f := by
  unfold supAvg
  obtain ⟨C', hC'⟩ := f.bdd
  have hbdd : BddAbove (Set.range (avgMultiset M f)) :=
    ⟨C', by rintro _ ⟨x, rfl⟩; exact avgMultiset_le hM (fun g => (abs_le.mp (hC' g)).2) x⟩
  exact le_csSup_of_le hbdd ⟨1, rfl⟩ (le_avgMultiset hM hf 1)

lemma banachSublinear_le {H : Type*} [CommGroup H] {f : BddFun H} {C : ℝ}
    (hf : ∀ g, f.toFun g ≤ C) : banachSublinear f ≤ C := by
  unfold banachSublinear
  obtain ⟨C', hC'⟩ := f.bdd
  have hbdd : BddBelow { r : ℝ | ∃ M : Multiset H, M ≠ 0 ∧ r = supAvg M f } := by
    refine ⟨-C', ?_⟩
    rintro _ ⟨M, hM, rfl⟩
    exact le_supAvg hM fun g => (abs_le.mp (hC' g)).1
  have hne : ({1} : Multiset H) ≠ 0 := by simp
  exact csInf_le_of_le hbdd ⟨{1}, hne, rfl⟩ (supAvg_le hne hf)

lemma le_banachSublinear {H : Type*} [CommGroup H] {f : BddFun H} {C : ℝ}
    (hf : ∀ g, C ≤ f.toFun g) : C ≤ banachSublinear f := by
  unfold banachSublinear
  have hnon : { r : ℝ | ∃ M : Multiset H, M ≠ 0 ∧ r = supAvg M f }.Nonempty :=
    ⟨supAvg {1} f, {1}, by simp, rfl⟩
  apply le_csInf hnon
  rintro _ ⟨M, hM, rfl⟩
  exact le_supAvg hM hf

lemma banachSublinear_bddAbove_range {H : Type*} [CommGroup H] {M : Multiset H}
    (f : BddFun H) : BddAbove (Set.range (avgMultiset M f)) := by
  rcases eq_or_ne M 0 with rfl | hM
  · refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    simp [avgMultiset]
  · obtain ⟨C, hC⟩ := f.bdd
    exact ⟨C, by rintro _ ⟨x, rfl⟩; exact avgMultiset_le hM (fun g => (abs_le.mp (hC g)).2) x⟩

lemma banachSublinear_bddBelow {H : Type*} [CommGroup H] (f : BddFun H) :
    BddBelow { r : ℝ | ∃ M : Multiset H, M ≠ 0 ∧ r = supAvg M f } := by
  obtain ⟨C, hC⟩ := f.bdd
  refine ⟨-C, ?_⟩
  rintro _ ⟨M, hM, rfl⟩
  exact le_supAvg hM fun g => (abs_le.mp (hC g)).1

lemma avgMultiset_smul {H : Type*} [CommGroup H] (M : Multiset H) (c : ℝ) (f : BddFun H)
    (x : H) : avgMultiset M (c • f) x = c * avgMultiset M f x := by
  unfold avgMultiset
  have hsum : (M.map (fun g => (c • f).toFun (g * x))).sum =
      c * (M.map (fun g => f.toFun (g * x))).sum := by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a M ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih]
      simp [BddFun.smul_apply, mul_add]
  rw [hsum, mul_div_assoc]

lemma supAvg_smul_le {H : Type*} [CommGroup H] {M : Multiset H} (_hM : M ≠ 0)
    (c : ℝ) (hc : 0 < c) (f : BddFun H) :
    supAvg M (c • f) ≤ c * supAvg M f := by
  unfold supAvg
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x, rfl⟩
  rw [avgMultiset_smul]
  exact mul_le_mul_of_nonneg_left (le_csSup (banachSublinear_bddAbove_range f) ⟨x, rfl⟩) hc.le

lemma banachSublinear_smul_le {H : Type*} [CommGroup H] (c : ℝ) (hc : 0 < c) (f : BddFun H) :
    banachSublinear (c • f) ≤ c * banachSublinear f := by
  have hle_M : ∀ M : Multiset H, M ≠ 0 → banachSublinear (c • f) ≤ c * supAvg M f := by
    intro M hM
    exact (csInf_le (banachSublinear_bddBelow (c • f)) ⟨M, hM, rfl⟩).trans
      (supAvg_smul_le hM c hc f)
  have hdiv : c⁻¹ * banachSublinear (c • f) ≤ banachSublinear f := by
    have hne : { r : ℝ | ∃ M : Multiset H, M ≠ 0 ∧ r = supAvg M f }.Nonempty :=
      ⟨supAvg {1} f, ({1} : Multiset H), by simp, rfl⟩
    apply le_csInf hne
    rintro _ ⟨M, hM, rfl⟩
    rw [inv_mul_le_iff₀ hc]
    exact hle_M M hM
  calc banachSublinear (c • f) = c * (c⁻¹ * banachSublinear (c • f)) := by field_simp
    _ ≤ c * banachSublinear f := mul_le_mul_of_nonneg_left hdiv hc.le

lemma banachSublinear_smul {H : Type*} [CommGroup H] (c : ℝ) (hc : 0 < c) (f : BddFun H) :
    banachSublinear (c • f) = c * banachSublinear f := by
  apply le_antisymm (banachSublinear_smul_le c hc f)
  have h := banachSublinear_smul_le c⁻¹ (inv_pos.mpr hc) (c • f)
  have h1 : c⁻¹ • (c • f) = f := BddFun.ext fun g => by
    simp [BddFun.smul_apply, inv_mul_cancel_left₀ hc.ne']
  rw [h1] at h
  calc c * banachSublinear f ≤ c * (c⁻¹ * banachSublinear (c • f)) :=
        mul_le_mul_of_nonneg_left h hc.le
    _ = banachSublinear (c • f) := by field_simp

lemma multiset_sum_swap {α β : Type*} (M₁ : Multiset α) (M₂ : Multiset β) (F : α → β → ℝ) :
    (M₂.map (fun b => (M₁.map (fun a => F a b)).sum)).sum =
      (M₁.map (fun a => (M₂.map (fun b => F a b)).sum)).sum := by
  induction M₂ using Multiset.induction_on with
  | empty => simp
  | cons b M₂ ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    clear ih
    have hadd : (M₁.map (fun a => F a b + (M₂.map (fun b' => F a b')).sum)).sum =
        (M₁.map (fun a => F a b)).sum + (M₁.map (fun a => (M₂.map (fun b' => F a b')).sum)).sum := by
      rw [← Multiset.sum_map_add]
    exact hadd.symm

lemma banachSublinear_add_le {H : Type*} [CommGroup H] (f₁ f₂ : BddFun H) :
    banachSublinear (f₁ + f₂) ≤ banachSublinear f₁ + banachSublinear f₂ := by
  have h12 : ∀ (M₁ M₂ : Multiset H), M₁ ≠ 0 → M₂ ≠ 0 →
      banachSublinear (f₁ + f₂) ≤ supAvg M₁ f₁ + supAvg M₂ f₂ := by
    intro M₁ M₂ hM₁ hM₂
    let M : Multiset H := M₂.bind (fun g₂ => M₁.map (fun g₁ => g₂ * g₁))
    have hcard : M.card = M₂.card * M₁.card := by simp [M]
    have hM : M ≠ 0 := by
      rw [← Multiset.card_pos, hcard]
      exact Nat.mul_pos (Multiset.card_pos.mpr hM₂) (Multiset.card_pos.mpr hM₁)
    have hle_sup : supAvg M (f₁ + f₂) ≤ supAvg M₁ f₁ + supAvg M₂ f₂ := by
      unfold supAvg
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨x, rfl⟩
      have havg_sum : avgMultiset M (f₁ + f₂) x = avgMultiset M f₁ x + avgMultiset M f₂ x := by
        unfold avgMultiset
        have hmap : (M.map (fun g => (f₁ + f₂).toFun (g * x))).sum =
            (M.map (fun g => f₁.toFun (g * x))).sum + (M.map (fun g => f₂.toFun (g * x))).sum := by
          simp only [BddFun.add_apply]
          induction M using Multiset.induction_on with
          | empty => simp
          | cons a M ih => simp [ih]; ring
        rw [hmap, add_div]
      have hpos1 : (0 : ℝ) < M₁.card := Nat.cast_pos.mpr (Multiset.card_pos.mpr hM₁)
      have hpos2 : (0 : ℝ) < M₂.card := Nat.cast_pos.mpr (Multiset.card_pos.mpr hM₂)
      have h1 : avgMultiset M f₁ x ≤ supAvg M₁ f₁ := by
        unfold avgMultiset
        rw [hcard, Nat.cast_mul, div_le_iff₀ (mul_pos hpos2 hpos1)]
        have hbind : (M.map (fun g => f₁.toFun (g * x))).sum =
            (M₂.map (fun g₂ => (M₁.map (fun g₁ => f₁.toFun (g₁ * (g₂ * x)))).sum)).sum := by
          dsimp only [M]
          rw [Multiset.map_bind, Multiset.sum_bind]
          refine congrArg Multiset.sum (Multiset.map_congr rfl fun g₂ _ => congrArg Multiset.sum ?_)
          rw [Multiset.map_map]
          exact Multiset.map_congr rfl fun g₁ _ => by simp [mul_left_comm, mul_comm]
        rw [hbind]
        calc (M₂.map (fun g₂ => (M₁.map (fun g₁ => f₁.toFun (g₁ * (g₂ * x)))).sum)).sum
            ≤ (M₂.map (fun _ => supAvg M₁ f₁ * (M₁.card : ℝ))).sum := by
              refine Multiset.sum_map_le_sum_map _ _ fun g₂ _ => ?_
              have hle : avgMultiset M₁ f₁ (g₂ * x) ≤ supAvg M₁ f₁ :=
                le_csSup (banachSublinear_bddAbove_range f₁) ⟨g₂ * x, rfl⟩
              unfold avgMultiset at hle
              rwa [div_le_iff₀ hpos1] at hle
          _ = supAvg M₁ f₁ * (M₂.card * M₁.card) := by simp; ring
      have h2 : avgMultiset M f₂ x ≤ supAvg M₂ f₂ := by
        unfold avgMultiset
        rw [hcard, Nat.cast_mul, div_le_iff₀ (mul_pos hpos2 hpos1)]
        have hbind : (M.map (fun g => f₂.toFun (g * x))).sum =
            (M₂.map (fun g₂ => (M₁.map (fun g₁ => f₂.toFun (g₂ * (g₁ * x)))).sum)).sum := by
          dsimp only [M]
          rw [Multiset.map_bind, Multiset.sum_bind]
          refine congrArg Multiset.sum (Multiset.map_congr rfl fun g₂ _ => congrArg Multiset.sum ?_)
          rw [Multiset.map_map]
          exact Multiset.map_congr rfl fun g₁ _ => by simp [mul_assoc]
        rw [hbind, multiset_sum_swap M₁ M₂ (fun g₁ g₂ => f₂.toFun (g₂ * (g₁ * x)))]
        calc (M₁.map (fun g₁ => (M₂.map (fun g₂ => f₂.toFun (g₂ * (g₁ * x)))).sum)).sum
            ≤ (M₁.map (fun _ => supAvg M₂ f₂ * (M₂.card : ℝ))).sum := by
              refine Multiset.sum_map_le_sum_map _ _ fun g₁ _ => ?_
              have hle : avgMultiset M₂ f₂ (g₁ * x) ≤ supAvg M₂ f₂ :=
                le_csSup (banachSublinear_bddAbove_range f₂) ⟨g₁ * x, rfl⟩
              unfold avgMultiset at hle
              rwa [div_le_iff₀ hpos2] at hle
          _ = supAvg M₂ f₂ * (M₂.card * M₁.card) := by simp; ring
      rw [havg_sum]
      exact add_le_add h1 h2
    exact (csInf_le (banachSublinear_bddBelow (f₁ + f₂)) ⟨M, hM, rfl⟩).trans hle_sup
  have h1' : ∀ M₂ : Multiset H, M₂ ≠ 0 →
      banachSublinear (f₁ + f₂) - supAvg M₂ f₂ ≤ banachSublinear f₁ := by
    intro M₂ hM₂
    have hne : { r : ℝ | ∃ M₁ : Multiset H, M₁ ≠ 0 ∧ r = supAvg M₁ f₁ }.Nonempty :=
      ⟨supAvg {1} f₁, ({1} : Multiset H), by simp, rfl⟩
    apply le_csInf hne
    rintro _ ⟨M₁, hM₁, rfl⟩
    exact sub_le_iff_le_add.mpr (h12 M₁ M₂ hM₁ hM₂)
  have h2' : banachSublinear (f₁ + f₂) - banachSublinear f₁ ≤ banachSublinear f₂ := by
    have hne : { r : ℝ | ∃ M₂ : Multiset H, M₂ ≠ 0 ∧ r = supAvg M₂ f₂ }.Nonempty :=
      ⟨supAvg {1} f₂, ({1} : Multiset H), by simp, rfl⟩
    apply le_csInf hne
    rintro _ ⟨M₂, hM₂, rfl⟩
    exact sub_le_comm.mp (h1' M₂ hM₂)
  linarith

lemma banachSublinear_leftTranslate_sub_le {H : Type*} [CommGroup H] (h : H) (f : BddFun H) :
    banachSublinear (BddFun.leftTranslate h f - f) ≤ 0 := by
  obtain ⟨C, hC⟩ := f.bdd
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 1)
  by_contra hgt
  push Not at hgt
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hgt (by positivity : 0 < 2 * C + 1))
  let M : Multiset H := (Finset.range (N + 1)).val.map (fun k => h ^ k)
  have hcard : M.card = N + 1 := by simp [M]
  have hM : M ≠ 0 := by rw [← Multiset.card_pos, hcard]; omega
  have hsup : supAvg M (BddFun.leftTranslate h f - f) ≤ 2 * C / (N + 1 : ℝ) := by
    unfold supAvg
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x, rfl⟩
    unfold avgMultiset
    have hpos : (0 : ℝ) < M.card := Nat.cast_pos.mpr (Multiset.card_pos.mpr hM)
    rw [div_le_iff₀ hpos, hcard, Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ (by positivity)]
    have hsum : (M.map (fun g => (BddFun.leftTranslate h f - f).toFun (g * x))).sum =
        f.toFun (h ^ (N + 1) * x) - f.toFun x := by
      dsimp only [M]
      rw [Multiset.map_map]
      have : (Finset.range (N + 1)).val.map ((fun g => (BddFun.leftTranslate h f - f).toFun (g * x)) ∘
          (fun k => h ^ k)) =
          (Finset.range (N + 1)).val.map (fun k => f.toFun (h ^ (k + 1) * x) - f.toFun (h ^ k * x)) := by
        congr 1
        ext k
        simp [BddFun.sub_apply, BddFun.leftTranslate_apply, pow_succ', mul_assoc]
      rw [this]
      change ∑ k ∈ Finset.range (N + 1), (f.toFun (h ^ (k + 1) * x) - f.toFun (h ^ k * x)) = _
      rw [Finset.sum_range_sub (fun k => f.toFun (h ^ k * x))]
      simp
    rw [hsum]
    calc f.toFun (h ^ (N + 1) * x) - f.toFun x
        ≤ |f.toFun (h ^ (N + 1) * x)| + |f.toFun x| := by
          linarith [le_abs_self (f.toFun (h ^ (N + 1) * x)), neg_le_abs (f.toFun x)]
      _ ≤ C + C := add_le_add (hC _) (hC _)
      _ = 2 * C := by ring
  have hle : banachSublinear (BddFun.leftTranslate h f - f) ≤ 2 * C / (N + 1 : ℝ) :=
    (csInf_le (banachSublinear_bddBelow _) ⟨M, hM, rfl⟩).trans hsup
  have hlt : 2 * C / (N + 1 : ℝ) < banachSublinear (BddFun.leftTranslate h f - f) := by
    calc 2 * C / (N + 1 : ℝ)
        ≤ (2 * C + 1) * (1 / ((N : ℝ) + 1)) := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ < (2 * C + 1) * (banachSublinear (BddFun.leftTranslate h f - f) / (2 * C + 1)) :=
          mul_lt_mul_of_pos_left hN (by positivity)
      _ = banachSublinear (BddFun.leftTranslate h f - f) := by
          field_simp
  linarith

noncomputable def meanOfCommGroup {H : Type*} [CommGroup H] :
    LeftInvariantMean H := by
  have hadd : ∀ f₁ f₂ : BddFun H, banachSublinear (f₁ + f₂) ≤ banachSublinear f₁ + banachSublinear f₂ :=
    banachSublinear_add_le
  have hmem : ∀ f : BddFun H, ∃ m : LeftInvariantMean H, True := by
    intro _
    obtain ⟨m, _, hm_le⟩ := exists_extension_of_le_sublinear
      ({ domain := (⊥ : Submodule ℝ (BddFun H)), toFun := 0 } : BddFun H →ₗ.[ℝ] ℝ)
      banachSublinear (fun c hc f => banachSublinear_smul c hc f) hadd (by
        intro x
        have hx : (x : BddFun H) = 0 := x.2
        change (0 : ℝ) ≤ banachSublinear (x : BddFun H)
        rw [hx]
        have hne : { r : ℝ | ∃ M : Multiset H, M ≠ 0 ∧ r = supAvg M (0 : BddFun H) }.Nonempty :=
          ⟨supAvg ({1} : Multiset H) (0 : BddFun H), ({1} : Multiset H), by simp, rfl⟩
        apply le_csInf hne
        rintro _ ⟨M, _, rfl⟩
        unfold supAvg avgMultiset
        simp [BddFun.zero_apply])
    refine ⟨⟨m, ?_, ?_, ?_⟩, trivial⟩
    · have h1 : m 1 ≤ 1 := (hm_le 1).trans (banachSublinear_le fun _ => le_rfl)
      have h2 : m (-1) ≤ -1 := (hm_le (-1)).trans (banachSublinear_le fun _ => le_rfl)
      rw [map_neg] at h2
      linarith
    · intro f hf
      have h1 : m (-f) ≤ 0 := (hm_le (-f)).trans (banachSublinear_le fun g => by
        simpa using hf g)
      rw [map_neg] at h1
      linarith
    · intro h f
      have h1 : m (BddFun.leftTranslate h f - f) ≤ 0 :=
        (hm_le _).trans (banachSublinear_leftTranslate_sub_le h f)
      have h2 : m (BddFun.leftTranslate h (-f) - (-f)) ≤ 0 :=
        (hm_le _).trans (banachSublinear_leftTranslate_sub_le h (-f))
      rw [map_sub, sub_nonpos] at h1
      rw [map_neg, map_sub, map_neg, map_neg, sub_nonpos] at h2
      linarith
  exact (hmem 0).choose

noncomputable def meanOfExact {G Q : Type*} [Group G] [Group Q]
    (π : G →* Q) (hsurj : Function.Surjective π)
    (mN : LeftInvariantMean π.ker) (mQ : LeftInvariantMean Q) :
    LeftInvariantMean G := by
  let restrictK : G → BddFun G →ₗ[ℝ] BddFun π.ker := fun g =>
    { toFun := fun f => ⟨fun n => f.toFun (g * n.1), by
        obtain ⟨C, hC⟩ := f.bdd
        exact ⟨C, fun n => hC (g * n.1)⟩⟩
      map_add' := fun _ _ => BddFun.ext fun n => rfl
      map_smul' := fun _ _ => BddFun.ext fun n => rfl }
  let liftQ : BddFun G →ₗ[ℝ] BddFun Q :=
    { toFun := fun f => ⟨fun q => mN.toLinearMap (restrictK (hsurj q).choose f), by
        obtain ⟨C, hC⟩ := f.bdd
        exact ⟨C, fun q => mN.abs_map_le fun n => hC _⟩⟩
      map_add' := fun f₁ f₂ => BddFun.ext fun q => by simp [map_add]
      map_smul' := fun c f => BddFun.ext fun q => by simp [map_smul] }
  have hliftQ_eq : ∀ (f : BddFun G) (g : G),
      (liftQ f).toFun (π g) = mN.toLinearMap (restrictK g f) := by
    intro f g
    change mN.toLinearMap (restrictK (hsurj (π g)).choose f) = mN.toLinearMap (restrictK g f)
    let g₀ := (hsurj (π g)).choose
    have hg₀ : π g₀ = π g := (hsurj (π g)).choose_spec
    let n₀ : π.ker := ⟨g₀⁻¹ * g, by simp [MonoidHom.mem_ker, hg₀]⟩
    have heq : restrictK g f = BddFun.leftTranslate n₀ (restrictK g₀ f) := BddFun.ext fun n => by
      simp [restrictK, n₀, mul_assoc]
    rw [heq, mN.map_leftTranslate]
  refine ⟨mQ.toLinearMap.comp liftQ, ?_, ?_, ?_⟩
  · have h1 : liftQ (1 : BddFun G) = 1 := BddFun.ext fun q => by
      change mN.toLinearMap (restrictK (hsurj q).choose (1 : BddFun G)) = 1
      have hres : restrictK (hsurj q).choose (1 : BddFun G) = 1 := BddFun.ext fun n => rfl
      rw [hres, mN.map_one]
    simp [h1, mQ.map_one]
  · intro f hf
    apply mQ.map_nonneg
    intro q
    apply mN.map_nonneg
    intro n
    exact hf _
  · intro h f
    have htr : liftQ (BddFun.leftTranslate h f) = BddFun.leftTranslate (π h) (liftQ f) :=
      BddFun.ext fun q => by
        obtain ⟨g, rfl⟩ := hsurj q
        rw [hliftQ_eq, BddFun.leftTranslate_apply, ← map_mul, hliftQ_eq]
        congr 1
        exact BddFun.ext fun n => by simp [restrictK, mul_assoc]
    simp only [LinearMap.comp_apply, htr, mQ.map_leftTranslate]

end CommGroupMean

end Step1

section Step2

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev Isom2 := E2 ≃ᵢ E2
abbrev Orth2 := E2 ≃ₗᵢ[ℝ] E2

noncomputable def toOrth2 : Isom2 →* Orth2 where
  toFun g := g.toRealLinearIsometryEquiv
  map_one' := by
    ext x
    simp [IsometryEquiv.toRealLinearIsometryEquiv_apply]
  map_mul' g h := by
    ext x
    simp only [IsometryEquiv.toRealLinearIsometryEquiv_apply, LinearIsometryEquiv.coe_mul,
      Function.comp_apply, IsometryEquiv.coe_mul]
    have hlin : g.toRealLinearIsometryEquiv (h x - h 0) =
        g.toRealLinearIsometryEquiv (h x) - g.toRealLinearIsometryEquiv (h 0) :=
      map_sub _ _ _
    simp only [IsometryEquiv.toRealLinearIsometryEquiv_apply] at hlin
    rw [hlin]
    abel

lemma toOrth2_surjective : Function.Surjective toOrth2 := by
  intro A
  refine ⟨A.toIsometryEquiv, ?_⟩
  ext x
  simp [toOrth2, IsometryEquiv.toRealLinearIsometryEquiv_apply]

noncomputable instance instCommGroupKerToOrth2 : CommGroup toOrth2.ker where
  mul_comm g₁ g₂ := by
    ext x
    have hg₁ : toOrth2 g₁.1 = 1 := g₁.2
    have hg₂ : toOrth2 g₂.1 = 1 := g₂.2
    have h1 : ∀ y : E2, g₁.1 y = y + g₁.1 0 := fun y => by
      have := congrArg (fun (A : Orth2) => A y) hg₁
      simp only [toOrth2, MonoidHom.coe_mk, OneHom.coe_mk, IsometryEquiv.toRealLinearIsometryEquiv_apply,
        LinearIsometryEquiv.coe_one, id_eq] at this
      exact eq_add_of_sub_eq this
    have h2 : ∀ y : E2, g₂.1 y = y + g₂.1 0 := fun y => by
      have := congrArg (fun (A : Orth2) => A y) hg₂
      simp only [toOrth2, MonoidHom.coe_mk, OneHom.coe_mk, IsometryEquiv.toRealLinearIsometryEquiv_apply,
        LinearIsometryEquiv.coe_one, id_eq] at this
      exact eq_add_of_sub_eq this
    rw [Subgroup.coe_mul, IsometryEquiv.coe_mul, Function.comp_apply, h1 (g₂.1 x), h2 x,
      Subgroup.coe_mul, IsometryEquiv.coe_mul, Function.comp_apply, h2 (g₁.1 x), h1 x]
    abel

noncomputable def orthDetHom : Orth2 →* ℝˣ where
  toFun A := Units.mk0 (LinearMap.det A.toLinearMap) (by
    intro h0
    have hcomp : A.toLinearMap.comp A.symm.toLinearMap = LinearMap.id := by
      ext x
      simp
    have hdet : LinearMap.det A.toLinearMap * LinearMap.det A.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
    rw [h0, zero_mul] at hdet
    exact zero_ne_one hdet)
  map_one' := by
    ext
    have h1 : (1 : Orth2).toLinearMap = LinearMap.id := by
      ext x
      rfl
    simp [h1]
  map_mul' A B := by
    ext
    have hmul : ((B.toLinearEquiv ≪≫ₗ A.toLinearEquiv : E2 ≃ₗ[ℝ] E2) : E2 →ₗ[ℝ] E2) =
        A.toLinearMap.comp B.toLinearMap := rfl
    change LinearMap.det ((B.toLinearEquiv ≪≫ₗ A.toLinearEquiv : E2 ≃ₗ[ℝ] E2) : E2 →ₗ[ℝ] E2) =
      LinearMap.det A.toLinearMap * LinearMap.det B.toLinearMap
    rw [hmul, LinearMap.det_comp]

noncomputable instance instCommGroupSO2 : CommGroup orthDetHom.ker where
  mul_comm A₁ A₂ := by
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    have hcomm_mat : ∀ (A B : orthDetHom.ker),
        LinearMap.toMatrix b.toBasis b.toBasis (A.1 * B.1).toLinearMap =
          LinearMap.toMatrix b.toBasis b.toBasis (B.1 * A.1).toLinearMap := by
      have hso2 : ∀ A : orthDetHom.ker,
          let M := LinearMap.toMatrix b.toBasis b.toBasis A.1.toLinearMap
          (M 0 0) ^ 2 + (M 1 0) ^ 2 = 1 ∧ (M 0 1) ^ 2 + (M 1 1) ^ 2 = 1 ∧
            M 0 0 * M 0 1 + M 1 0 * M 1 1 = 0 ∧ M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
        intro A
        let M := LinearMap.toMatrix b.toBasis b.toBasis A.1.toLinearMap
        have he0 : ‖A.1 (b 0)‖ = 1 := by
          rw [A.1.norm_map, b.orthonormal.1 0]
        have he1 : ‖A.1 (b 1)‖ = 1 := by
          rw [A.1.norm_map, b.orthonormal.1 1]
        have hdot : inner ℝ (A.1 (b 0)) (A.1 (b 1)) = 0 := by
          rw [A.1.inner_map_map]
          exact b.orthonormal.2 (by decide)
        have hM_mul : ∀ j, A.1 (b j) = M 0 j • b 0 + M 1 j • b 1 := by
          intro j
          have hrep := b.toBasis.sum_repr (A.1 (b j))
          rw [Fin.sum_univ_two] at hrep
          simpa [M, LinearMap.toMatrix_apply] using hrep.symm
        have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
          have h1 : (orthDetHom A.1 : ℝ) = 1 := congrArg Units.val A.2
          simp only [orthDetHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0] at h1
          rw [← LinearMap.det_toMatrix b.toBasis A.1.toLinearMap, Matrix.det_fin_two] at h1
          exact h1
        have hnorm0 : (M 0 0) ^ 2 + (M 1 0) ^ 2 = 1 := by
          have h := congrArg (fun x => x ^ 2) he0
          rw [hM_mul 0, norm_add_pow_two_real, inner_smul_left, inner_smul_right,
            b.orthonormal.2 (by decide)] at h
          simp only [mul_zero, add_zero, norm_smul, b.orthonormal.1, mul_one,
            Real.norm_eq_abs, sq_abs, one_pow] at h
          exact h
        have hnorm1 : (M 0 1) ^ 2 + (M 1 1) ^ 2 = 1 := by
          have h := congrArg (fun x => x ^ 2) he1
          rw [hM_mul 1, norm_add_pow_two_real, inner_smul_left, inner_smul_right,
            b.orthonormal.2 (by decide)] at h
          simp only [mul_zero, add_zero, norm_smul, b.orthonormal.1, mul_one,
            Real.norm_eq_abs, sq_abs, one_pow] at h
          exact h
        have hinner : M 0 0 * M 0 1 + M 1 0 * M 1 1 = 0 := by
          rw [hM_mul 0, hM_mul 1, inner_add_left, inner_add_right, inner_add_right] at hdot
          simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
            real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow, mul_one,
            b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1),
            b.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0), mul_zero, add_zero, zero_add] at hdot
          linarith [hdot]
        exact ⟨hnorm0, hnorm1, hinner, hdet⟩
      have hrot : ∀ A : orthDetHom.ker,
          let M := LinearMap.toMatrix b.toBasis b.toBasis A.1.toLinearMap
          M 1 1 = M 0 0 ∧ M 0 1 = -M 1 0 := by
        intro A
        obtain ⟨h1, h2, h3, h4⟩ := hso2 A
        have hsq : (LinearMap.toMatrix b.toBasis b.toBasis A.1.toLinearMap 0 0 -
            LinearMap.toMatrix b.toBasis b.toBasis A.1.toLinearMap 1 1) ^ 2 +
            (LinearMap.toMatrix b.toBasis b.toBasis A.1.toLinearMap 0 1 +
            LinearMap.toMatrix b.toBasis b.toBasis A.1.toLinearMap 1 0) ^ 2 = 0 := by
          nlinarith
        have hsq1 : LinearMap.toMatrix b.toBasis b.toBasis A.1.toLinearMap 0 0 -
            LinearMap.toMatrix b.toBasis b.toBasis A.1.toLinearMap 1 1 = 0 := by nlinarith
        have hsq2 : LinearMap.toMatrix b.toBasis b.toBasis A.1.toLinearMap 0 1 +
            LinearMap.toMatrix b.toBasis b.toBasis A.1.toLinearMap 1 0 = 0 := by nlinarith
        exact ⟨by linarith, by linarith⟩
      intro A B
      have hmulA : LinearMap.toMatrix b.toBasis b.toBasis (A.1 * B.1).toLinearMap =
          LinearMap.toMatrix b.toBasis b.toBasis A.1.toLinearMap *
          LinearMap.toMatrix b.toBasis b.toBasis B.1.toLinearMap := by
        rw [← LinearMap.toMatrix_mul]
        rfl
      have hmulB : LinearMap.toMatrix b.toBasis b.toBasis (B.1 * A.1).toLinearMap =
          LinearMap.toMatrix b.toBasis b.toBasis B.1.toLinearMap *
          LinearMap.toMatrix b.toBasis b.toBasis A.1.toLinearMap := by
        rw [← LinearMap.toMatrix_mul]
        rfl
      rw [hmulA, hmulB]
      obtain ⟨hA1, hA2⟩ := hrot A
      obtain ⟨hB1, hB2⟩ := hrot B
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hA1, hA2, hB1, hB2] <;> ring
    have hlin : (A₁.1 * A₂.1).toLinearMap = (A₂.1 * A₁.1).toLinearMap :=
      (LinearMap.toMatrix b.toBasis b.toBasis).injective (hcomm_mat A₁ A₂)
    apply Subtype.ext
    apply LinearIsometryEquiv.ext
    intro x
    exact LinearMap.congr_fun hlin x

noncomputable instance instCommGroupSO2Range : CommGroup orthDetHom.rangeRestrict.ker where
  mul_comm A₁ A₂ := by
    have h := mul_comm
      (⟨A₁.1, by simpa [MonoidHom.mem_ker, Subtype.ext_iff] using A₁.2⟩ : orthDetHom.ker)
      ⟨A₂.1, by simpa [MonoidHom.mem_ker, Subtype.ext_iff] using A₂.2⟩
    exact Subtype.ext (congrArg (fun X : orthDetHom.ker => (X : Orth2)) h)

noncomputable def meanOrth2 : LeftInvariantMean Orth2 :=
  meanOfExact orthDetHom.rangeRestrict orthDetHom.rangeRestrict_surjective
    (meanOfCommGroup) (meanOfCommGroup)

noncomputable def meanIsom2 : LeftInvariantMean Isom2 :=
  meanOfExact toOrth2 toOrth2_surjective meanOfCommGroup meanOrth2

end Step2

section Step3

open MeasureTheory

lemma isometry_measurePreserving (g : Isom2) : MeasurePreserving g volume volume := by
  have heq : (g : E2 → E2) = (· + g 0) ∘ g.toRealLinearIsometryEquiv := by
    ext x
    simp [IsometryEquiv.toRealLinearIsometryEquiv_apply]
  rw [heq]
  exact (measurePreserving_add_right volume (g 0)).comp (LinearIsometryEquiv.measurePreserving _)

lemma integral_isometry_comp (g : Isom2) (φ : E2 → ℝ) :
    ∫ x, φ (g x) ∂volume = ∫ y, φ y ∂volume :=
  (isometry_measurePreserving g).integral_comp' (f := g.toHomeomorph.toMeasurableEquiv) φ

noncomputable def bddSuppSubmodule : Submodule ℝ (BddFun E2) where
  carrier := { f : BddFun E2 | Bornology.IsBounded (Function.support f.toFun) }
  zero_mem' := by
    change Bornology.IsBounded (Function.support (0 : BddFun E2).toFun)
    have hsupp : Function.support (0 : BddFun E2).toFun = ∅ := by
      ext x
      simp [BddFun.zero_apply]
    rw [hsupp]
    exact Bornology.isBounded_empty
  add_mem' {f g} hf hg := by
    have hf' : Bornology.IsBounded (Function.support f.toFun) := hf
    have hg' : Bornology.IsBounded (Function.support g.toFun) := hg
    change Bornology.IsBounded (Function.support (f + g).toFun)
    exact (hf'.union hg').subset (Function.support_add f.toFun g.toFun)
  smul_mem' c f hf := by
    have hf' : Bornology.IsBounded (Function.support f.toFun) := hf
    change Bornology.IsBounded (Function.support (c • f).toFun)
    exact hf'.subset (Function.support_const_smul_subset c f.toFun)

abbrev BddSupp := ↥bddSuppSubmodule

noncomputable def transBddSupp (g : Isom2) : BddSupp →ₗ[ℝ] BddSupp where
  toFun f := ⟨⟨fun x => f.1.toFun (g x), by
    obtain ⟨C, hC⟩ := f.1.bdd
    exact ⟨C, fun x => hC (g x)⟩⟩, by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E2)).mp f.2
    refine (Metric.isBounded_closedBall (x := g.symm 0) (r := R)).subset ?_
    intro x hx
    simp only [Function.mem_support] at hx
    have hmem : g x ∈ Metric.closedBall (0 : E2) R := hR (by simpa [Function.mem_support] using hx)
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem ⊢
    rw [← dist_eq_norm, ← g.dist_eq x (g.symm 0), g.apply_symm_apply]
    simpa [dist_eq_norm] using hmem⟩
  map_add' f₁ f₂ := Subtype.ext (BddFun.ext fun _ => rfl)
  map_smul' c f := Subtype.ext (BddFun.ext fun _ => rfl)

@[simp]
lemma transBddSupp_apply (g : Isom2) (f : BddSupp) (x : E2) :
    (transBddSupp g f).1.toFun x = f.1.toFun (g x) := rfl

lemma transBddSupp_mul (g h : Isom2) (f : BddSupp) :
    transBddSupp h (transBddSupp g f) = transBddSupp (g * h) f :=
  Subtype.ext (BddFun.ext fun _ => rfl)

noncomputable def upperInt (f : BddSupp) : ℝ :=
  sInf { r : ℝ | ∃ φ : E2 → ℝ, Integrable φ volume ∧ (∀ x, f.1.toFun x ≤ φ x) ∧ r = ∫ x, φ x ∂volume }

lemma upperInt_set_nonempty (f : BddSupp) :
    { r : ℝ | ∃ φ : E2 → ℝ, Integrable φ volume ∧ (∀ x, f.1.toFun x ≤ φ x) ∧ r = ∫ x, φ x ∂volume }.Nonempty := by
  obtain ⟨C, hC⟩ := f.1.bdd
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E2)).mp f.2
  let φ : E2 → ℝ := (Metric.closedBall (0 : E2) R).indicator (fun _ => max C 0)
  have hφ : Integrable φ volume := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const (hs := measure_closedBall_lt_top.ne)
  refine ⟨∫ x, φ x ∂volume, φ, hφ, fun x => ?_, rfl⟩
  by_cases hx : x ∈ Metric.closedBall (0 : E2) R
  · simp only [φ, Set.indicator_of_mem hx]
    exact (le_abs_self _).trans ((hC x).trans (le_max_left _ _))
  · have hfx : f.1.toFun x = 0 := by
      by_contra hne
      exact hx (hR (by simpa [Function.mem_support] using hne))
    simp [φ, hx, hfx]

lemma upperInt_set_bddBelow (f : BddSupp) :
    BddBelow { r : ℝ | ∃ φ : E2 → ℝ, Integrable φ volume ∧ (∀ x, f.1.toFun x ≤ φ x) ∧ r = ∫ x, φ x ∂volume } := by
  obtain ⟨C, hC⟩ := f.1.bdd
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E2)).mp f.2
  let ψ : E2 → ℝ := (Metric.closedBall (0 : E2) R).indicator (fun _ => -max C 0)
  have hψ : Integrable ψ volume := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const (hs := measure_closedBall_lt_top.ne)
  refine ⟨∫ x, ψ x ∂volume, ?_⟩
  rintro r ⟨φ, hφ, hle, rfl⟩
  refine integral_mono hψ hφ (fun x => ?_)
  by_cases hx : x ∈ Metric.closedBall (0 : E2) R
  · simp only [ψ, Set.indicator_of_mem hx]
    have hlow : -max C 0 ≤ f.1.toFun x := by
      have h1 : -C ≤ f.1.toFun x := neg_le_of_abs_le (hC x)
      linarith [le_max_left C 0]
    exact hlow.trans (hle x)
  · have hfx : f.1.toFun x = 0 := by
      by_contra hne
      exact hx (hR (by simpa [Function.mem_support] using hne))
    simp only [ψ, Set.indicator_of_notMem hx]
    simpa [hfx] using hle x

lemma upperInt_trans (g : Isom2) (f : BddSupp) :
    upperInt (transBddSupp g f) = upperInt f := by
  unfold upperInt
  congr 1
  ext r
  constructor
  · rintro ⟨φ, hφ, hle, rfl⟩
    refine ⟨φ ∘ g.symm,
      ((isometry_measurePreserving g.symm).integrable_comp_emb
        g.symm.toHomeomorph.measurableEmbedding).2 hφ,
      fun y => ?_, (integral_isometry_comp g.symm φ).symm⟩
    simpa using hle (g.symm y)
  · rintro ⟨φ, hφ, hle, rfl⟩
    refine ⟨φ ∘ g,
      ((isometry_measurePreserving g).integrable_comp_emb
        g.toHomeomorph.measurableEmbedding).2 hφ,
      fun x => hle (g x), (integral_isometry_comp g φ).symm⟩

lemma upperInt_smul (c : ℝ) (hc : 0 < c) (f : BddSupp) :
    upperInt (c • f) = c * upperInt f := by
  unfold upperInt
  apply le_antisymm
  · have h1 : ∀ r ∈ { r : ℝ | ∃ φ : E2 → ℝ, Integrable φ volume ∧ (∀ x, f.1.toFun x ≤ φ x) ∧ r = ∫ x, φ x ∂volume },
        c⁻¹ * sInf { r : ℝ | ∃ φ : E2 → ℝ, Integrable φ volume ∧ (∀ x, (c • f).1.toFun x ≤ φ x) ∧ r = ∫ x, φ x ∂volume } ≤ r := by
      rintro r ⟨φ, hφ, hle, rfl⟩
      have hle_sInf : sInf { r : ℝ | ∃ φ : E2 → ℝ, Integrable φ volume ∧ (∀ x, (c • f).1.toFun x ≤ φ x) ∧ r = ∫ x, φ x ∂volume } ≤
          c * ∫ x, φ x ∂volume := by
        refine csInf_le (upperInt_set_bddBelow (c • f)) ⟨c • φ, hφ.smul c, fun x => ?_, ?_⟩
        · simp only [Submodule.coe_smul, BddFun.smul_apply, Pi.smul_apply, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hle x) hc.le
        · simp only [Pi.smul_apply]; rw [integral_smul, smul_eq_mul]
      calc c⁻¹ * sInf _ ≤ c⁻¹ * (c * ∫ x, φ x ∂volume) :=
            mul_le_mul_of_nonneg_left hle_sInf (inv_nonneg.mpr hc.le)
        _ = ∫ x, φ x ∂volume := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    have hinf := le_csInf (upperInt_set_nonempty f) h1
    calc sInf _ = c * (c⁻¹ * sInf _) := by rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
      _ ≤ c * _ := mul_le_mul_of_nonneg_left hinf hc.le
  · apply le_csInf (upperInt_set_nonempty (c • f))
    rintro r ⟨φ, hφ, hle, rfl⟩
    have hle_sInf : sInf { r : ℝ | ∃ φ : E2 → ℝ, Integrable φ volume ∧ (∀ x, f.1.toFun x ≤ φ x) ∧ r = ∫ x, φ x ∂volume } ≤
        c⁻¹ * ∫ x, φ x ∂volume := by
      refine csInf_le (upperInt_set_bddBelow f) ⟨c⁻¹ • φ, hφ.smul c⁻¹, fun x => ?_, ?_⟩
      · have hx : c * f.1.toFun x ≤ φ x := hle x
        simp only [Pi.smul_apply, smul_eq_mul]
        calc f.1.toFun x = c⁻¹ * (c * f.1.toFun x) := by
              rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
          _ ≤ c⁻¹ * φ x := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hc.le)
      · simp only [Pi.smul_apply]; rw [integral_smul, smul_eq_mul]
    calc c * sInf _ ≤ c * (c⁻¹ * ∫ x, φ x ∂volume) := mul_le_mul_of_nonneg_left hle_sInf hc.le
      _ = ∫ x, φ x ∂volume := by rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

lemma upperInt_add (f₁ f₂ : BddSupp) :
    upperInt (f₁ + f₂) ≤ upperInt f₁ + upperInt f₂ := by
  have h1 : ∀ r₂ ∈ { r : ℝ | ∃ φ : E2 → ℝ, Integrable φ volume ∧ (∀ x, f₂.1.toFun x ≤ φ x) ∧ r = ∫ x, φ x ∂volume },
      upperInt (f₁ + f₂) - r₂ ≤ upperInt f₁ := by
    rintro r₂ ⟨φ₂, hφ₂, hle₂, rfl⟩
    apply le_csInf (upperInt_set_nonempty f₁)
    rintro r₁ ⟨φ₁, hφ₁, hle₁, rfl⟩
    rw [sub_le_iff_le_add]
    refine csInf_le (upperInt_set_bddBelow (f₁ + f₂)) ⟨φ₁ + φ₂, hφ₁.add hφ₂, fun x => ?_, ?_⟩
    · exact add_le_add (hle₁ x) (hle₂ x)
    · exact (integral_add hφ₁ hφ₂).symm
  have h2 : ∀ r₂ ∈ { r : ℝ | ∃ φ : E2 → ℝ, Integrable φ volume ∧ (∀ x, f₂.1.toFun x ≤ φ x) ∧ r = ∫ x, φ x ∂volume },
      upperInt (f₁ + f₂) - upperInt f₁ ≤ r₂ := by
    intro r₂ hr₂
    linarith [h1 r₂ hr₂]
  have hinf : upperInt (f₁ + f₂) - upperInt f₁ ≤ upperInt f₂ :=
    le_csInf (upperInt_set_nonempty f₂) h2
  linarith

lemma upperInt_nonpos_of_nonpos {f : BddSupp} (hf : ∀ x, f.1.toFun x ≤ 0) :
    upperInt f ≤ 0 := by
  refine csInf_le (upperInt_set_bddBelow f) ⟨0, integrable_zero _ _ _, hf, by simp⟩

noncomputable def integrableSubmodule : Submodule ℝ BddSupp where
  carrier := { f : BddSupp | Integrable f.1.toFun volume }
  zero_mem' := integrable_zero _ _ _
  add_mem' hf hg := hf.add hg
  smul_mem' c _f hf := hf.smul c

noncomputable def lebesgueFunctional : integrableSubmodule →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f.1.1.toFun x ∂volume
  map_add' f g := integral_add f.2 g.2
  map_smul' c f := by
    simp only [RingHom.id_apply]
    change ∫ x, c • f.1.1.toFun x ∂volume = c * ∫ x, f.1.1.toFun x ∂volume
    rw [integral_smul, smul_eq_mul]

private lemma hahnBanach_hf :
    ∀ f : ({ domain := integrableSubmodule, toFun := lebesgueFunctional } : BddSupp →ₗ.[ℝ] ℝ).domain,
      lebesgueFunctional f ≤ upperInt f.1 := by
  intro f
  apply le_csInf (upperInt_set_nonempty f.1)
  rintro r ⟨φ, hφ, hle, rfl⟩
  exact integral_mono f.2 hφ hle

private lemma hahnBanach_ex :
    ∃ g : BddSupp →ₗ[ℝ] ℝ,
      (∀ x : ({ domain := integrableSubmodule, toFun := lebesgueFunctional } : BddSupp →ₗ.[ℝ] ℝ).domain,
        g x = lebesgueFunctional x) ∧
      ∀ x, g x ≤ upperInt x :=
  exists_extension_of_le_sublinear
    ⟨integrableSubmodule, lebesgueFunctional⟩
    upperInt upperInt_smul upperInt_add hahnBanach_hf

noncomputable def hahnBanachInt : BddSupp →ₗ[ℝ] ℝ :=
  hahnBanach_ex.choose

lemma hahnBanachInt_extends (f : BddSupp) (hf : Integrable f.1.toFun volume) :
    hahnBanachInt f = ∫ x, f.1.toFun x ∂volume :=
  hahnBanach_ex.choose_spec.1 ⟨f, hf⟩

lemma hahnBanachInt_le (f : BddSupp) : hahnBanachInt f ≤ upperInt f :=
  hahnBanach_ex.choose_spec.2 f

lemma hahnBanachInt_nonneg {f : BddSupp} (hf : ∀ x, 0 ≤ f.1.toFun x) :
    0 ≤ hahnBanachInt f := by
  have h1 : hahnBanachInt (-f) ≤ upperInt (-f) := hahnBanachInt_le (-f)
  have h2 : upperInt (-f) ≤ 0 := upperInt_nonpos_of_nonpos (fun x => neg_nonpos.mpr (hf x))
  rw [map_neg] at h1
  linarith

noncomputable def isomOrbit (f : BddSupp) : BddFun Isom2 where
  toFun h := hahnBanachInt (transBddSupp h f)
  bdd := by
    refine ⟨max (upperInt f) (upperInt (-f)), fun h => ?_⟩
    have h1 : hahnBanachInt (transBddSupp h f) ≤ upperInt f := by
      simpa [upperInt_trans] using hahnBanachInt_le (transBddSupp h f)
    have h2 : -hahnBanachInt (transBddSupp h f) ≤ upperInt (-f) := by
      have hn := hahnBanachInt_le (transBddSupp h (-f))
      rw [upperInt_trans] at hn
      rw [map_neg, map_neg] at hn
      linarith
    exact abs_le.mpr ⟨by linarith [le_max_right (upperInt f) (upperInt (-f))],
      h1.trans (le_max_left _ _)⟩

lemma isomOrbit_add (f₁ f₂ : BddSupp) : isomOrbit (f₁ + f₂) = isomOrbit f₁ + isomOrbit f₂ :=
  BddFun.ext fun h => by simp [isomOrbit, map_add]

lemma isomOrbit_smul (c : ℝ) (f : BddSupp) : isomOrbit (c • f) = c • isomOrbit f :=
  BddFun.ext fun h => by simp [isomOrbit, map_smul]

lemma isomOrbit_trans_inv (g : Isom2) (f : BddSupp) :
    isomOrbit (transBddSupp g⁻¹ f) = BddFun.leftTranslate g⁻¹ (isomOrbit f) :=
  BddFun.ext fun h => by simp [isomOrbit, BddFun.leftTranslate, transBddSupp_mul]

noncomputable def invFunctional (f : BddSupp) : ℝ :=
  meanIsom2.toLinearMap (isomOrbit f)

lemma invFunctional_add (f₁ f₂ : BddSupp) :
    invFunctional (f₁ + f₂) = invFunctional f₁ + invFunctional f₂ := by
  simp [invFunctional, isomOrbit_add, map_add]

lemma invFunctional_smul (c : ℝ) (f : BddSupp) :
    invFunctional (c • f) = c * invFunctional f := by
  simp [invFunctional, isomOrbit_smul, map_smul, smul_eq_mul]

lemma invFunctional_zero : invFunctional 0 = 0 := by
  simpa using invFunctional_smul 0 0

lemma invFunctional_nonneg {f : BddSupp} (hf : ∀ x, 0 ≤ f.1.toFun x) :
    0 ≤ invFunctional f := by
  apply meanIsom2.map_nonneg
  intro h
  exact hahnBanachInt_nonneg (fun x => hf (h x))

lemma invFunctional_mono {f₁ f₂ : BddSupp} (hle : ∀ x, f₁.1.toFun x ≤ f₂.1.toFun x) :
    invFunctional f₁ ≤ invFunctional f₂ := by
  have hdiff : 0 ≤ invFunctional (f₂ - f₁) := invFunctional_nonneg (fun x => sub_nonneg.mpr (hle x))
  have hsub : f₂ = f₁ + (f₂ - f₁) := by abel
  rw [hsub, invFunctional_add]
  linarith

lemma invFunctional_trans_inv (g : Isom2) (f : BddSupp) :
    invFunctional (transBddSupp g⁻¹ f) = invFunctional f := by
  unfold invFunctional
  rw [isomOrbit_trans_inv, meanIsom2.map_leftTranslate]

lemma invFunctional_eq_integral (f : BddSupp) (hf : Integrable f.1.toFun volume) :
    invFunctional f = ∫ x, f.1.toFun x ∂volume := by
  have horb : isomOrbit f = (∫ x, f.1.toFun x ∂volume) • (1 : BddFun Isom2) :=
    BddFun.ext fun h => by
      have hth : Integrable (transBddSupp h f).1.toFun volume :=
        ((isometry_measurePreserving h).integrable_comp_emb
          h.toHomeomorph.measurableEmbedding).2 hf
      simp [isomOrbit, hahnBanachInt_extends _ hth, BddFun.smul_apply, BddFun.one_apply,
        transBddSupp_apply, integral_isometry_comp h f.1.toFun]
  unfold invFunctional
  rw [horb, map_smul, meanIsom2.map_one, smul_eq_mul, mul_one]

noncomputable def indBddSupp (S : Set E2) (hS : Bornology.IsBounded S) : BddSupp :=
  ⟨⟨S.indicator 1, ⟨1, fun x => by
    by_cases hx : x ∈ S <;> simp [hx]⟩⟩,
    hS.subset (fun x hx => by
      by_contra hnx
      simp [hnx] at hx)⟩

@[simp]
lemma indBddSupp_apply (S : Set E2) (hS : Bornology.IsBounded S) (x : E2) :
    (indBddSupp S hS).1.toFun x = S.indicator 1 x := rfl

noncomputable def banachMu (A : Set E2) : ENNReal :=
  ⨆ n : ℕ, ENNReal.ofReal (invFunctional (indBddSupp (A ∩ Metric.closedBall 0 n)
    (Metric.isBounded_closedBall.subset Set.inter_subset_right)))

lemma banachMu_isBanachMeasure : IsBanachMeasure banachMu := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 : ∀ n : ℕ,
        invFunctional (indBddSupp (∅ ∩ Metric.closedBall (0 : E2) n)
          (Metric.isBounded_closedBall.subset Set.inter_subset_right)) = 0 := by
      intro n
      have hzero : indBddSupp (∅ ∩ Metric.closedBall (0 : E2) n)
          (Metric.isBounded_closedBall.subset Set.inter_subset_right) = 0 :=
        Subtype.ext (BddFun.ext fun x => by simp)
      rw [hzero, invFunctional_zero]
    simp only [banachMu]
    simp_rw [h0]
    simp
  · intro A₁ A₂ hdisj
    let f : Set E2 → ℕ → ENNReal := fun A n =>
      ENNReal.ofReal (invFunctional (indBddSupp (A ∩ Metric.closedBall 0 n)
        (Metric.isBounded_closedBall.subset Set.inter_subset_right)))
    have hf_mono : ∀ A {n m : ℕ}, n ≤ m → f A n ≤ f A m := by
      intro A n m hnm
      refine ENNReal.ofReal_le_ofReal (invFunctional_mono fun x => ?_)
      simp only [indBddSupp_apply]
      by_cases hx : x ∈ A ∩ Metric.closedBall 0 n
      · have hx' : x ∈ A ∩ Metric.closedBall 0 m :=
          ⟨hx.1, Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hnm) hx.2⟩
        simp [hx, hx']
      · by_cases hx' : x ∈ A ∩ Metric.closedBall 0 m <;> simp [hx, hx']
    have hadd : ∀ n : ℕ, f (A₁ ∪ A₂) n = f A₁ n + f A₂ n := by
      intro n
      have hdisjn : Disjoint (A₁ ∩ Metric.closedBall 0 n) (A₂ ∩ Metric.closedBall 0 n) :=
        hdisj.mono Set.inter_subset_left Set.inter_subset_left
      have hind : indBddSupp ((A₁ ∪ A₂) ∩ Metric.closedBall 0 n)
          (Metric.isBounded_closedBall.subset Set.inter_subset_right) =
          indBddSupp (A₁ ∩ Metric.closedBall 0 n)
            (Metric.isBounded_closedBall.subset Set.inter_subset_right) +
          indBddSupp (A₂ ∩ Metric.closedBall 0 n)
            (Metric.isBounded_closedBall.subset Set.inter_subset_right) :=
        Subtype.ext (BddFun.ext fun x => by
          simp only [indBddSupp_apply, BddFun.add_apply, Submodule.coe_add]
          rw [Set.union_inter_distrib_right, Set.indicator_union_of_disjoint hdisjn])
      have hnn1 : 0 ≤ invFunctional (indBddSupp (A₁ ∩ Metric.closedBall 0 n)
          (Metric.isBounded_closedBall.subset Set.inter_subset_right)) :=
        invFunctional_nonneg fun x => by by_cases hx : x ∈ A₁ ∩ Metric.closedBall 0 n <;> simp [hx]
      have hnn2 : 0 ≤ invFunctional (indBddSupp (A₂ ∩ Metric.closedBall 0 n)
          (Metric.isBounded_closedBall.subset Set.inter_subset_right)) :=
        invFunctional_nonneg fun x => by by_cases hx : x ∈ A₂ ∩ Metric.closedBall 0 n <;> simp [hx]
      simp only [f]
      rw [hind, invFunctional_add, ENNReal.ofReal_add hnn1 hnn2]
    change ⨆ n, f (A₁ ∪ A₂) n = (⨆ n, f A₁ n) + (⨆ n, f A₂ n)
    simp_rw [hadd]
    apply le_antisymm
    · exact iSup_le fun n => add_le_add (le_iSup (f A₁) n) (le_iSup (f A₂) n)
    · rw [ENNReal.iSup_add]
      refine iSup_le fun n₁ => ?_
      rw [ENNReal.add_iSup]
      refine iSup_le fun n₂ => ?_
      exact le_iSup_of_le (max n₁ n₂)
        (add_le_add (hf_mono A₁ (le_max_left n₁ n₂)) (hf_mono A₂ (le_max_right n₁ n₂)))
  · intro g A
    have hle : ∀ (g : Isom2) (A : Set E2), banachMu (g '' A) ≤ banachMu A := by
      intro g A
      refine iSup_le fun n => ?_
      obtain ⟨m, hm⟩ := exists_nat_ge (‖g.symm 0‖ + n)
      have hsub : (g '' A) ∩ Metric.closedBall (0 : E2) n ⊆
          g '' (A ∩ Metric.closedBall (0 : E2) m) := by
        rintro y ⟨⟨x, hxA, rfl⟩, hy⟩
        refine ⟨x, ⟨hxA, ?_⟩, rfl⟩
        rw [Metric.mem_closedBall] at hy ⊢
        calc dist x 0 ≤ dist x (g.symm 0) + dist (g.symm 0) 0 := dist_triangle _ _ _
          _ = dist (g x) 0 + ‖g.symm 0‖ := by
              rw [← g.dist_eq x (g.symm 0), g.apply_symm_apply, dist_zero_right, dist_zero_right]
          _ ≤ n + ‖g.symm 0‖ := add_le_add hy le_rfl
          _ ≤ (m : ℝ) := by linarith
      have hind : transBddSupp g⁻¹ (indBddSupp (A ∩ Metric.closedBall 0 m)
          (Metric.isBounded_closedBall.subset Set.inter_subset_right)) =
          indBddSupp (g '' (A ∩ Metric.closedBall 0 m))
            (by
              refine (Metric.isBounded_closedBall (x := g 0) (r := m)).subset ?_
              rintro _ ⟨x, hx, rfl⟩
              rw [Metric.mem_closedBall, g.dist_eq]
              exact hx.2) := Subtype.ext (BddFun.ext fun y => by
        simp only [transBddSupp_apply, indBddSupp_apply]
        by_cases hy : y ∈ g '' (A ∩ Metric.closedBall 0 m)
        · obtain ⟨x, hx, rfl⟩ := hy
          have hx' : g⁻¹ (g x) ∈ A ∩ Metric.closedBall 0 m := by simpa using hx
          rw [Set.indicator_of_mem hx', Set.indicator_of_mem (Set.mem_image_of_mem g hx)]
          rfl
        · have hy' : g⁻¹ y ∉ A ∩ Metric.closedBall 0 m := by
            intro hmem
            exact hy ⟨g⁻¹ y, hmem, by simp⟩
          rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy])
      refine le_iSup_of_le m (ENNReal.ofReal_le_ofReal ?_)
      calc invFunctional (indBddSupp ((g '' A) ∩ Metric.closedBall 0 n)
            (Metric.isBounded_closedBall.subset Set.inter_subset_right))
          ≤ invFunctional (indBddSupp (g '' (A ∩ Metric.closedBall 0 m))
            (by
              refine (Metric.isBounded_closedBall (x := g 0) (r := m)).subset ?_
              rintro _ ⟨x, hx, rfl⟩
              rw [Metric.mem_closedBall, g.dist_eq]
              exact hx.2)) := invFunctional_mono fun y => by
                by_cases hy : y ∈ (g '' A) ∩ Metric.closedBall 0 n
                · simp [hy, hsub hy]
                · by_cases hy' : y ∈ g '' (A ∩ Metric.closedBall 0 m) <;> simp [hy, hy']
        _ = invFunctional (transBddSupp g⁻¹ (indBddSupp (A ∩ Metric.closedBall 0 m)
            (Metric.isBounded_closedBall.subset Set.inter_subset_right))) := by rw [hind]
        _ = invFunctional (indBddSupp (A ∩ Metric.closedBall 0 m)
            (Metric.isBounded_closedBall.subset Set.inter_subset_right)) :=
            invFunctional_trans_inv g _
    refine le_antisymm (hle g A) ?_
    calc banachMu A = banachMu (g.symm '' (g '' A)) := by simp [Set.image_image]
      _ ≤ banachMu (g '' A) := hle g.symm (g '' A)
  · intro A hA
    have hstep : ∀ n : ℕ,
        ENNReal.ofReal (invFunctional (indBddSupp (A ∩ Metric.closedBall 0 n)
          (Metric.isBounded_closedBall.subset Set.inter_subset_right))) =
        volume (A ∩ Metric.closedBall (0 : E2) n) := by
      intro n
      have hnull : NullMeasurableSet (A ∩ Metric.closedBall (0 : E2) n) volume :=
        hA.inter measurableSet_closedBall.nullMeasurableSet
      have hint : Integrable ((A ∩ Metric.closedBall (0 : E2) n).indicator (1 : E2 → ℝ)) volume := by
        refine IntegrableOn.integrable_indicator₀ ?_ hnull
        refine integrableOn_const (hs := ?_)
        exact ((measure_mono Set.inter_subset_right).trans_lt measure_closedBall_lt_top).ne
      rw [invFunctional_eq_integral _ hint]
      simp only [indBddSupp_apply]
      have hae : (A ∩ Metric.closedBall (0 : E2) n).indicator (1 : E2 → ℝ) =ᵐ[volume]
          (toMeasurable volume (A ∩ Metric.closedBall (0 : E2) n)).indicator 1 :=
        indicator_ae_eq_of_ae_eq_set hnull.toMeasurable_ae_eq.symm
      rw [integral_congr_ae hae, integral_indicator_one (measurableSet_toMeasurable _ _)]
      rw [measureReal_def, measure_toMeasurable]
      exact ENNReal.ofReal_toReal
        ((measure_mono Set.inter_subset_right).trans_lt measure_closedBall_lt_top).ne
    simp only [banachMu]
    simp_rw [hstep]
    have hmono : Monotone (fun n : ℕ => A ∩ Metric.closedBall (0 : E2) n) := by
      intro n m hnm
      exact Set.inter_subset_inter_right A (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hnm))
    rw [← hmono.measure_iUnion]
    have hunion : (⋃ n : ℕ, A ∩ Metric.closedBall (0 : E2) n) = A := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
      constructor
      · rintro ⟨_, hx, _⟩
        exact hx
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
        exact ⟨n, hx, hn⟩
    rw [hunion]

end Step3

section Step4

open MeasureTheory

private noncomputable def spanSqrt2 : Submodule ℚ ℝ := Submodule.span ℚ {Real.sqrt 2}

private lemma one_notMem_spanSqrt2 : (1 : ℝ) ∉ spanSqrt2 := by
  intro hmem
  rw [spanSqrt2, Submodule.mem_span_singleton] at hmem
  obtain ⟨q, hq⟩ := hmem
  have hq' : (q : ℝ) * Real.sqrt 2 = 1 := by
    simpa [Rat.smul_def] using hq
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hq'
  have hsq : Real.sqrt 2 = ((q⁻¹ : ℚ) : ℝ) := by
    push_cast
    field_simp [Rat.cast_ne_zero.mpr hq0]
    linarith
  exact irrational_sqrt_two ⟨q⁻¹, hsq.symm⟩

private lemma quoOne_ne_zero : spanSqrt2.mkQ (1 : ℝ) ≠ 0 := by
  intro h0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
  exact one_notMem_spanSqrt2 h0

private noncomputable def spanQuoOne : Submodule ℚ (ℝ ⧸ spanSqrt2) :=
  Submodule.span ℚ {spanSqrt2.mkQ (1 : ℝ)}

private noncomputable def spanQuoOneCompl : Submodule ℚ (ℝ ⧸ spanSqrt2) :=
  (Submodule.exists_isCompl spanQuoOne).choose

private lemma spanQuoOne_isCompl : IsCompl spanQuoOne spanQuoOneCompl :=
  (Submodule.exists_isCompl spanQuoOne).choose_spec

private noncomputable def inclQ : ℚ →ₗ[ℚ] (ℝ ⧸ spanSqrt2) :=
  spanQuoOne.subtype.comp
    (LinearEquiv.toSpanNonzeroSingleton ℚ (ℝ ⧸ spanSqrt2) (spanSqrt2.mkQ 1) quoOne_ne_zero).toLinearMap

private lemma inclQ_injective : Function.Injective inclQ :=
  spanQuoOne.injective_subtype.comp (LinearEquiv.injective _)

private lemma inclQ_range : LinearMap.range inclQ = spanQuoOne := by
  ext y
  simp only [inclQ, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
    spanQuoOne, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q, rfl⟩
  · rintro ⟨q, rfl⟩
    exact ⟨q, rfl⟩

noncomputable def phiQ : ℝ →ₗ[ℚ] ℚ :=
  (LinearMap.linearProjOfIsCompl spanQuoOneCompl inclQ inclQ_injective
    (by simpa [inclQ_range] using spanQuoOne_isCompl)).comp spanSqrt2.mkQ

@[simp]
lemma phiQ_one : phiQ 1 = 1 := by
  have hi : inclQ 1 = spanSqrt2.mkQ 1 := by
    change (1 : ℚ) • spanSqrt2.mkQ 1 = spanSqrt2.mkQ 1
    exact one_smul _ _
  change LinearMap.linearProjOfIsCompl spanQuoOneCompl inclQ inclQ_injective _ (spanSqrt2.mkQ 1) = 1
  rw [← hi, LinearMap.linearProjOfIsCompl_apply_left]

@[simp]
lemma phiQ_sqrt_two : phiQ (Real.sqrt 2) = 0 := by
  have hmem : Real.sqrt 2 ∈ spanSqrt2 := Submodule.subset_span rfl
  have hq : spanSqrt2.mkQ (Real.sqrt 2) = 0 := by
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  simp [phiQ, hq]

lemma phiQ_one_add_rat_mul_sqrt_two (r : ℚ) : phiQ (1 + (r : ℝ) * Real.sqrt 2) = 1 := by
  have hr : (r : ℝ) * Real.sqrt 2 = r • Real.sqrt 2 := (Rat.smul_def r (Real.sqrt 2)).symm
  rw [map_add, hr, map_smul, phiQ_one, phiQ_sqrt_two, smul_zero, add_zero]

def counterSet : Set E2 := { x : E2 | Even ⌊phiQ (x 0)⌋ }

lemma banachMu_mono {A B : Set E2} (hAB : A ⊆ B) : banachMu A ≤ banachMu B := by
  have hunion : B = A ∪ (B \ A) := (Set.union_sdiff_cancel hAB).symm
  have hdisj : Disjoint A (B \ A) := disjoint_sdiff_self_right
  have hadd := banachMu_isBanachMeasure.2.1 A (B \ A) hdisj
  rw [← hunion] at hadd
  rw [hadd]
  exact le_self_add

noncomputable def addIso (v : E2) : Isom2 where
  toEquiv := Equiv.addRight v
  isometry_toFun := Isometry.of_dist_eq fun x y => by simp [dist_eq_norm]

lemma addIso_apply (v x : E2) : addIso v x = x + v := rfl

lemma addIso_counterSet (r : ℚ) :
    let a : ℝ := 1 + (r : ℝ) * Real.sqrt 2
    let v : E2 := a • (EuclideanSpace.basisFun (Fin 2) ℝ) 0
    (addIso v) '' counterSet = counterSetᶜ := by
  intro a v
  have hv0 : v 0 = a := by
    simp [v, EuclideanSpace.basisFun_apply]
  have hflip : ∀ x : E2, x + v ∈ counterSet ↔ x ∉ counterSet := by
    intro x
    simp only [counterSet, Set.mem_ofPred_eq, PiLp.add_apply, hv0]
    have hphi : phiQ (x 0 + a) = phiQ (x 0) + 1 := by
      rw [map_add, phiQ_one_add_rat_mul_sqrt_two r]
    rw [hphi, Int.floor_add_one, Int.even_add_one]
  ext y
  simp only [Set.mem_image, addIso_apply, Set.mem_compl_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact mt (hflip x).mp (not_not.mpr hx)
  · intro hy
    refine ⟨y - v, ?_, sub_add_cancel y v⟩
    by_contra hny
    have hmem : (y - v) + v ∈ counterSet := (hflip (y - v)).mpr hny
    rw [sub_add_cancel] at hmem
    exact hy hmem

private lemma ball_sdiff_volume (x : E2) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    banachMu (Metric.ball x (ε + δ) \ Metric.ball x ε) =
      ENNReal.ofReal (((ε + δ) ^ Module.finrank ℝ E2 - ε ^ Module.finrank ℝ E2) *
        (volume (Metric.ball (0 : E2) 1)).toReal) := by
  have hdiff_meas : NullMeasurableSet (Metric.ball x (ε + δ) \ Metric.ball x ε) volume :=
    (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet).nullMeasurableSet
  rw [banachMu_isBanachMeasure.2.2.2 _ hdiff_meas]
  have hsub : Metric.ball x ε ⊆ Metric.ball x (ε + δ) :=
    Metric.ball_subset_ball (by linarith)
  have hfin_e : volume (Metric.ball x ε) ≠ ⊤ :=
    ((measure_mono Metric.ball_subset_closedBall).trans_lt measure_closedBall_lt_top).ne
  rw [measure_sdiff hsub Metric.isOpen_ball.nullMeasurableSet hfin_e]
  rw [Measure.addHaar_ball_of_pos volume x (by linarith : 0 < ε + δ),
    Measure.addHaar_ball_of_pos volume x hε]
  have hfin01 : volume (Metric.ball (0 : E2) 1) ≠ ⊤ :=
    ((measure_mono Metric.ball_subset_closedBall).trans_lt measure_closedBall_lt_top).ne
  have hc_eq : volume (Metric.ball (0 : E2) 1) =
      ENNReal.ofReal (volume (Metric.ball (0 : E2) 1)).toReal :=
    (ENNReal.ofReal_toReal hfin01).symm
  conv_lhs => rw [hc_eq]
  rw [← ENNReal.ofReal_mul (pow_nonneg (by linarith) _),
    ← ENNReal.ofReal_mul (pow_nonneg hε.le _),
    ← ENNReal.ofReal_sub _ (mul_nonneg (pow_nonneg hε.le _) ENNReal.toReal_nonneg),
    sub_mul]

private lemma ennreal_toReal_add_ofReal_le {a b : ENNReal} {r : ℝ}
    (hb : b ≠ ⊤) (hr : 0 ≤ r) (h : a ≤ b + ENNReal.ofReal r) :
    a.toReal ≤ b.toReal + r := by
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hb, ENNReal.ofReal_ne_top⟩) h
  rwa [ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr] at h1

private lemma banachMu_inter_le_compl (S : Set E2)
    (hshift : ∀ δ : ℝ, 0 < δ → ∃ v : E2, ‖v‖ < δ ∧ (addIso v) '' S = Sᶜ)
    (x : E2) {ε : ℝ} (hε : 0 < ε) :
    banachMu (Metric.ball x ε ∩ S) ≤ banachMu (Metric.ball x ε ∩ Sᶜ) := by
  have hfin_ball : banachMu (Metric.ball x ε) ≠ ⊤ := by
    rw [banachMu_isBanachMeasure.2.2.2 _ Metric.isOpen_ball.measurableSet.nullMeasurableSet]
    exact ((measure_mono Metric.ball_subset_closedBall).trans_lt measure_closedBall_lt_top).ne
  have hfinS : banachMu (Metric.ball x ε ∩ S) ≠ ⊤ :=
    ((banachMu_mono Set.inter_subset_left).trans_lt hfin_ball.lt_top).ne
  have hfinSc : banachMu (Metric.ball x ε ∩ Sᶜ) ≠ ⊤ :=
    ((banachMu_mono Set.inter_subset_left).trans_lt hfin_ball.lt_top).ne
  have hle_real : (banachMu (Metric.ball x ε ∩ S)).toReal ≤
      (banachMu (Metric.ball x ε ∩ Sᶜ)).toReal := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hcont : Continuous (fun r : ℝ =>
        r ^ Module.finrank ℝ E2 * (volume (Metric.ball (0 : E2) 1)).toReal) :=
      (continuous_pow (Module.finrank ℝ E2)).mul continuous_const
    obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := ε)) η hη
    let δ := min (δ₀ / 2) (ε / 2)
    have hδpos : 0 < δ := lt_min (half_pos hδ₀pos) (half_pos hε)
    have hδdist : dist (ε + δ) ε < δ₀ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδpos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₀pos)
    have hη_bound :
        ((ε + δ) ^ Module.finrank ℝ E2 - ε ^ Module.finrank ℝ E2) *
          (volume (Metric.ball (0 : E2) 1)).toReal < η := by
      have h := hδ₀ hδdist
      rw [Real.dist_eq] at h
      have hlt := lt_of_abs_lt h
      linarith
    obtain ⟨v, hvnorm, hvimg⟩ := hshift δ hδpos
    have himg : (addIso v) '' (Metric.ball x ε ∩ S) = Metric.ball (x + v) ε ∩ Sᶜ := by
      ext y
      simp only [Set.mem_image, Set.mem_inter_iff, addIso_apply]
      constructor
      · rintro ⟨z, ⟨hzb, hzS⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · simpa [Metric.mem_ball, dist_add_right] using hzb
        · rw [← hvimg]
          exact ⟨z, hzS, rfl⟩
      · rintro ⟨hyb, hySc⟩
        rw [← hvimg] at hySc
        obtain ⟨z, hzS, rfl⟩ := hySc
        refine ⟨z, ⟨?_, hzS⟩, rfl⟩
        simpa [Metric.mem_ball, addIso_apply, dist_add_right] using hyb
    have hball_sub : Metric.ball (x + v) ε ⊆ Metric.ball x (ε + δ) := by
      intro y hy
      rw [Metric.mem_ball] at hy ⊢
      have hdist_v : dist (x + v) x = ‖v‖ := by
        rw [dist_eq_norm, add_sub_cancel_left]
      have htri := dist_triangle y (x + v) x
      linarith
    have hmono1 : banachMu (Metric.ball x ε ∩ S) ≤
        banachMu (Metric.ball x (ε + δ) ∩ Sᶜ) := by
      rw [← banachMu_isBanachMeasure.2.2.1 (addIso v), himg]
      exact banachMu_mono (Set.inter_subset_inter_left Sᶜ hball_sub)
    have hsplit : Metric.ball x (ε + δ) ∩ Sᶜ =
        (Metric.ball x ε ∩ Sᶜ) ∪ ((Metric.ball x (ε + δ) \ Metric.ball x ε) ∩ Sᶜ) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, Metric.mem_ball]
      constructor
      · rintro ⟨hy1, hy2⟩
        by_cases hy0 : dist y x < ε
        · exact Or.inl ⟨hy0, hy2⟩
        · exact Or.inr ⟨⟨hy1, hy0⟩, hy2⟩
      · rintro (⟨hy0, hy2⟩ | ⟨⟨hy1, _⟩, hy2⟩)
        · exact ⟨hy0.trans (lt_add_of_pos_right ε hδpos), hy2⟩
        · exact ⟨hy1, hy2⟩
    have hdisj : Disjoint (Metric.ball x ε ∩ Sᶜ) ((Metric.ball x (ε + δ) \ Metric.ball x ε) ∩ Sᶜ) := by
      rw [Set.disjoint_left]
      intro y ⟨hy1, _⟩ ⟨⟨_, hy2⟩, _⟩
      exact hy2 hy1
    have hdiff_vol := ball_sdiff_volume x hε hδpos
    have hbound : banachMu (Metric.ball x ε ∩ S) ≤
        banachMu (Metric.ball x ε ∩ Sᶜ) + banachMu (Metric.ball x (ε + δ) \ Metric.ball x ε) := by
      calc banachMu (Metric.ball x ε ∩ S)
          ≤ banachMu (Metric.ball x (ε + δ) ∩ Sᶜ) := hmono1
        _ = banachMu (Metric.ball x ε ∩ Sᶜ) +
              banachMu ((Metric.ball x (ε + δ) \ Metric.ball x ε) ∩ Sᶜ) := by
            rw [hsplit]
            exact banachMu_isBanachMeasure.2.1 _ _ hdisj
        _ ≤ banachMu (Metric.ball x ε ∩ Sᶜ) + banachMu (Metric.ball x (ε + δ) \ Metric.ball x ε) :=
            add_le_add le_rfl (banachMu_mono Set.inter_subset_left)
    rw [hdiff_vol] at hbound
    have hnonneg : 0 ≤ ((ε + δ) ^ Module.finrank ℝ E2 - ε ^ Module.finrank ℝ E2) *
        (volume (Metric.ball (0 : E2) 1)).toReal := by
      have hpow : 0 ≤ (ε + δ) ^ Module.finrank ℝ E2 - ε ^ Module.finrank ℝ E2 :=
        sub_nonneg.mpr (pow_le_pow_left₀ hε.le (by linarith) _)
      exact mul_nonneg hpow ENNReal.toReal_nonneg
    have hreal := ennreal_toReal_add_ofReal_le hfinSc hnonneg hbound
    linarith
  exact (ENNReal.toReal_le_toReal hfinS hfinSc).mp hle_real

lemma banachMu_inter_counterSet (x : E2) {ε : ℝ} (hε : 0 < ε) :
    banachMu (Metric.ball x ε ∩ counterSet) = banachMu (Metric.ball x ε ∩ counterSetᶜ) := by
  have hshift : ∀ δ : ℝ, 0 < δ → ∃ v : E2, ‖v‖ < δ ∧ (addIso v) '' counterSet = counterSetᶜ := by
    intro δ hδ
    have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show (-1 - δ) / Real.sqrt 2 < (-1 + δ) / Real.sqrt 2 by
      exact div_lt_div_of_pos_right (by linarith) hsqrt2)
    let a : ℝ := 1 + (r : ℝ) * Real.sqrt 2
    let v : E2 := a • (EuclideanSpace.basisFun (Fin 2) ℝ) 0
    refine ⟨v, ?_, addIso_counterSet r⟩
    have ha_lt : |a| < δ := by
      rw [abs_lt]
      have hmul1 : -1 - δ < (r : ℝ) * Real.sqrt 2 := (div_lt_iff₀ hsqrt2).mp hr1
      have hmul2 : (r : ℝ) * Real.sqrt 2 < -1 + δ := (lt_div_iff₀ hsqrt2).mp hr2
      constructor <;> linarith
    simpa [v, norm_smul, (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0] using ha_lt
  have hshift_c : ∀ δ : ℝ, 0 < δ → ∃ v : E2, ‖v‖ < δ ∧ (addIso v) '' counterSetᶜ = counterSetᶜᶜ := by
    intro δ hδ
    obtain ⟨v, hvnorm, hvimg⟩ := hshift δ hδ
    refine ⟨v, hvnorm, ?_⟩
    rw [compl_compl]
    ext y
    simp only [Set.mem_image, Set.mem_compl_iff, addIso_apply]
    constructor
    · rintro ⟨z, hz, rfl⟩
      by_contra hny
      have hmem : z + v ∈ (addIso v) '' counterSet := by rwa [hvimg]
      obtain ⟨w, hw, hwv⟩ := hmem
      have heq : w = z := (addIso v).injective hwv
      exact hz (heq ▸ hw)
    · intro hy
      refine ⟨y - v, ?_, sub_add_cancel y v⟩
      intro hy_mem
      have hmem : (y - v) + v ∈ (addIso v) '' counterSet := ⟨y - v, hy_mem, rfl⟩
      rw [hvimg, sub_add_cancel] at hmem
      exact hmem hy
  have h2 := banachMu_inter_le_compl counterSetᶜ hshift_c x hε
  rw [compl_compl] at h2
  exact le_antisymm (banachMu_inter_le_compl counterSet hshift x hε) h2

lemma banachMu_ratio_eq_half (x : E2) {ε : ℝ} (hε : 0 < ε) :
    banachMu (Metric.ball x ε ∩ counterSet) / banachMu (Metric.ball x ε) = 1 / 2 := by
  have heq := banachMu_inter_counterSet x hε
  have hdisj : Disjoint (Metric.ball x ε ∩ counterSet) (Metric.ball x ε ∩ counterSetᶜ) :=
    disjoint_compl_right.mono inf_le_right inf_le_right
  have hunion : Metric.ball x ε = (Metric.ball x ε ∩ counterSet) ∪ (Metric.ball x ε ∩ counterSetᶜ) :=
    (Set.inter_union_compl _ _).symm
  have hsum : banachMu (Metric.ball x ε) = 2 * banachMu (Metric.ball x ε ∩ counterSet) := by
    conv_lhs => rw [hunion]
    rw [banachMu_isBanachMeasure.2.1 _ _ hdisj, ← heq, two_mul]
  have hvol : banachMu (Metric.ball x ε) = volume (Metric.ball x ε) :=
    banachMu_isBanachMeasure.2.2.2 _ Metric.isOpen_ball.measurableSet.nullMeasurableSet
  have hpos : 0 < banachMu (Metric.ball x ε) := by
    rw [hvol]
    exact Metric.isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self hε⟩
  have htop : banachMu (Metric.ball x ε) ≠ ⊤ := by
    rw [hvol]
    exact ((measure_mono Metric.ball_subset_closedBall).trans_lt measure_closedBall_lt_top).ne
  have hm0 : banachMu (Metric.ball x ε ∩ counterSet) ≠ 0 := by
    intro h0
    rw [hsum, h0, mul_zero] at hpos
    exact lt_irrefl _ hpos
  have hmtop : banachMu (Metric.ball x ε ∩ counterSet) ≠ ⊤ := by
    intro hinf
    rw [hsum, hinf, ENNReal.mul_top (by norm_num)] at htop
    exact htop rfl
  rw [hsum]
  simpa using ENNReal.mul_div_mul_right (1 : ENNReal) 2 hm0 hmtop

lemma not_hasDensity_counterSet (x : E2) :
    ¬ HasDensity banachMu counterSet x 0 ∧ ¬ HasDensity banachMu counterSet x 1 := by
  have hhalf : Filter.Tendsto
      (fun ε : ℝ => banachMu (Metric.ball x ε ∩ counterSet) / banachMu (Metric.ball x ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2 : ENNReal)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (banachMu_ratio_eq_half x hε).symm
  have hne0 : (1 / 2 : ENNReal) ≠ 0 := by simp
  have hne1 : (1 / 2 : ENNReal) ≠ 1 := by
    intro h
    have h1 : (2 : ENNReal)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel (by simp) (by simp)
    have h2 := congrArg (fun z : ENNReal => z * 2) h
    rw [one_div, h1, one_mul] at h2
    exact absurd h2 (by norm_num)
  exact ⟨fun hd => hne0 (tendsto_nhds_unique hhalf hd),
    fun hd => hne1 (tendsto_nhds_unique hhalf hd)⟩

end Step4

end MO337847

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337847.main) := by
  intro h
  have hzero := h MO337847.banachMu MO337847.banachMu_isBanachMeasure MO337847.counterSet
  have huniv :
      {x | ¬ (OMA.S_mo_337847.HasDensity MO337847.banachMu MO337847.counterSet x 0 ∨
        OMA.S_mo_337847.HasDensity MO337847.banachMu MO337847.counterSet x 1)} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, not_or, Set.mem_univ, iff_true]
    exact MO337847.not_hasDensity_counterSet x
  rw [huniv, MO337847.banachMu_isBanachMeasure.2.2.2 Set.univ MeasurableSet.univ.nullMeasurableSet]
    at hzero
  have hpos : (0 : ENNReal) < MeasureTheory.volume (Metric.ball (0 : MO337847.E2) 1) :=
    Metric.isOpen_ball.measure_pos MeasureTheory.volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hle : MeasureTheory.volume (Metric.ball (0 : MO337847.E2) 1) ≤
      MeasureTheory.volume (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) :=
    MeasureTheory.measure_mono (Set.subset_univ _)
  rw [hzero] at hle
  exact not_lt_of_ge hle hpos
