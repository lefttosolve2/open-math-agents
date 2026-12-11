import OMAReductions.R_arxiv_2407_05827_R1
import Mathlib

open OMA.S_arxiv_2407_05827

namespace Arxiv240705827H2

/-- An induced subdigraph on `S` is acyclic (admits a strict topological ranking). -/
def Acyclic {n : ℕ} (D : Fin n → Fin n → Prop) (S : Finset (Fin n)) : Prop :=
  ∃ r : Fin n → ℤ, ∀ i ∈ S, ∀ j ∈ S, D i j → r i < r j

/-- `U` can be covered by `k` acyclic vertex sets. -/
def Colorable {n : ℕ} (D : Fin n → Fin n → Prop) (U : Finset (Fin n)) (k : ℕ) : Prop :=
  ∃ f : Fin k → Finset (Fin n), (∀ x ∈ U, ∃ c, x ∈ f c) ∧ ∀ c, Acyclic D (f c)

/-- `D` has no digons (and no loops) on `S`. -/
def IsOrient {n : ℕ} (D : Fin n → Fin n → Prop) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ (D x y ∧ D y x)

/-- `D` is semicomplete on `S`. -/
def IsSemi {n : ℕ} (D : Fin n → Fin n → Prop) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → D x y ∨ D y x

lemma isOrient_subset {n : ℕ} {D : Fin n → Fin n → Prop} {S T : Finset (Fin n)}
    (hsub : T ⊆ S) (h : IsOrient D S) : IsOrient D T :=
  fun x hx y hy => h x (hsub hx) y (hsub hy)

lemma isSemi_subset {n : ℕ} {D : Fin n → Fin n → Prop} {S T : Finset (Fin n)}
    (hsub : T ⊆ S) (h : IsSemi D S) : IsSemi D T :=
  fun x hx y hy => h x (hsub hx) y (hsub hy)

lemma colorable_to_ranked {n b : ℕ} {D : Fin n → Fin n → Prop} {U : Finset (Fin n)}
    (hb : 0 < b) (h : Colorable D U b) :
    ∃ (c : Fin n → Fin b) (r : Fin n → ℤ),
      ∀ i ∈ U, ∀ j ∈ U, D i j → c i = c j → r i < r j := by
  classical
  obtain ⟨f, hcov, hacyc⟩ := h
  choose rf hrf using hacyc
  let c : Fin n → Fin b := fun x =>
    if hx : x ∈ U then Classical.choose (hcov x hx) else ⟨0, hb⟩
  refine ⟨c, fun x => rf (c x) x, ?_⟩
  intro i hi j hj hij hcij
  have hfi : i ∈ f (c i) := by
    simp only [c, dif_pos hi]
    exact Classical.choose_spec (hcov i hi)
  have hfj : j ∈ f (c i) := by
    rw [hcij]
    simp only [c, dif_pos hj]
    exact Classical.choose_spec (hcov j hj)
  dsimp only
  rw [← hcij]
  exact hrf (c i) i hfi j hfj hij

lemma colorable_empty {n : ℕ} (D : Fin n → Fin n → Prop) : Colorable D ∅ 0 :=
  ⟨Fin.elim0, by simp, fun c => Fin.elim0 c⟩

lemma colorable_mono {n : ℕ} {D : Fin n → Fin n → Prop} {U₁ U₂ : Finset (Fin n)}
    {k₁ k₂ : ℕ} (hsub : U₁ ⊆ U₂) (hk : k₁ ≤ k₂) (h : Colorable D U₂ k₁) :
    Colorable D U₁ k₂ := by
  classical
  obtain ⟨f, hcov, hacyc⟩ := h
  refine ⟨fun c => if hc : c.val < k₁ then f ⟨c.val, hc⟩ else ∅, ?_, ?_⟩
  · intro x hx
    obtain ⟨c, hc⟩ := hcov x (hsub hx)
    refine ⟨⟨c.val, lt_of_lt_of_le c.isLt hk⟩, ?_⟩
    simpa [c.isLt] using hc
  · intro c
    by_cases hc : c.val < k₁
    · simpa [hc] using hacyc ⟨c.val, hc⟩
    · simp only [dif_neg hc]
      exact ⟨fun _ => 0, by simp⟩

lemma colorable_union {n : ℕ} {D : Fin n → Fin n → Prop} {U₁ U₂ : Finset (Fin n)}
    {k₁ k₂ : ℕ} (h₁ : Colorable D U₁ k₁) (h₂ : Colorable D U₂ k₂) :
    Colorable D (U₁ ∪ U₂) (k₁ + k₂) := by
  classical
  obtain ⟨f₁, hcov₁, hacyc₁⟩ := h₁
  obtain ⟨f₂, hcov₂, hacyc₂⟩ := h₂
  refine ⟨fun c => if hc : c.val < k₁ then f₁ ⟨c.val, hc⟩
      else f₂ ⟨c.val - k₁, by omega⟩, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · obtain ⟨c, hc⟩ := hcov₁ x hx1
      refine ⟨⟨c.val, by omega⟩, ?_⟩
      simpa [c.isLt] using hc
    · obtain ⟨c, hc⟩ := hcov₂ x hx2
      refine ⟨⟨k₁ + c.val, by omega⟩, ?_⟩
      have hnot : ¬ k₁ + c.val < k₁ := by omega
      simp only [dif_neg hnot]
      convert hc using 2
      exact Fin.ext (by dsimp; omega)
  · intro c
    by_cases hc : c.val < k₁
    · simpa [hc] using hacyc₁ ⟨c.val, hc⟩
    · simpa [hc] using hacyc₂ ⟨c.val - k₁, by omega⟩

lemma colorable_one_of_acyclic {n : ℕ} {D : Fin n → Fin n → Prop} {S : Finset (Fin n)}
    (h : Acyclic D S) : Colorable D S 1 :=
  ⟨fun _ => S, fun _ hx => ⟨0, hx⟩, fun _ => h⟩

lemma colorable_pull_acyclic {n : ℕ} {D : Fin n → Fin n → Prop} {U T : Finset (Fin n)}
    {k : ℕ} (hT : Acyclic D T) (hR : Colorable D (U \ T) k) : Colorable D U (k + 1) := by
  have hsub : U ⊆ (U \ T) ∪ T := fun x hx => by
    by_cases hxt : x ∈ T
    · exact Finset.mem_union_right _ hxt
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxt⟩)
  exact colorable_mono hsub le_rfl (colorable_union hR (colorable_one_of_acyclic hT))

lemma acyclic_subset {n : ℕ} {D : Fin n → Fin n → Prop} {S T : Finset (Fin n)}
    (hsub : T ⊆ S) (h : Acyclic D S) : Acyclic D T := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, fun i hi j hj hij => hr i (hsub hi) j (hsub hj) hij⟩

lemma acyclic_empty {n : ℕ} (D : Fin n → Fin n → Prop) : Acyclic D ∅ :=
  ⟨fun _ => 0, by simp⟩

lemma acyclic_singleton {n : ℕ} {D : Fin n → Fin n → Prop} {v : Fin n} (hv : ¬ D v v) :
    Acyclic D {v} :=
  ⟨fun _ => 0, fun i hi j hj hij => by
    rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj] at hij
    exact absurd hij hv⟩

lemma acyclic_sandwich {n : ℕ} {D : Fin n → Fin n → Prop} {S T : Finset (Fin n)}
    (hS : Acyclic D S) (hT : Acyclic D T) (hno : ∀ s ∈ S, ∀ t ∈ T, ¬ D t s) :
    Acyclic D (S ∪ T) := by
  classical
  obtain ⟨rS, hrS⟩ := hS
  obtain ⟨rT, hrT⟩ := hT
  by_cases hSne : S.Nonempty
  · by_cases hTne : T.Nonempty
    · obtain ⟨sMax, hsMax, hmax⟩ := S.exists_max_image rS hSne
      obtain ⟨tMin, htMin, hmin⟩ := T.exists_min_image rT hTne
      let shift : ℤ := rS sMax - rT tMin + 1
      refine ⟨fun x => if x ∈ S then rS x else rT x + shift, ?_⟩
      intro i hi j hj hij
      rcases Finset.mem_union.mp hi with hiS | hiT <;>
      rcases Finset.mem_union.mp hj with hjS | hjT
      · simp only [if_pos hiS, if_pos hjS]; exact hrS i hiS j hjS hij
      · by_cases hjS' : j ∈ S
        · simp only [if_pos hiS, if_pos hjS']; exact hrS i hiS j hjS' hij
        · simp only [if_pos hiS, if_neg hjS']
          have h1 := hmax i hiS
          have h2 := hmin j hjT
          dsimp [shift]; omega
      · by_cases hiS' : i ∈ S
        · simp only [if_pos hiS', if_pos hjS]; exact hrS i hiS' j hjS hij
        · exact absurd hij (hno j hjS i hiT)
      · by_cases hiS' : i ∈ S
        · by_cases hjS' : j ∈ S
          · simp only [if_pos hiS', if_pos hjS']; exact hrS i hiS' j hjS' hij
          · simp only [if_pos hiS', if_neg hjS']
            have h1 := hmax i hiS'
            have h2 := hmin j hjT
            dsimp [shift]; omega
        · by_cases hjS' : j ∈ S
          · exact absurd hij (hno j hjS' i hiT)
          · simp only [if_neg hiS', if_neg hjS']
            have := hrT i hiT j hjT hij
            omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hTne, Finset.union_empty]
      exact ⟨rS, hrS⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.empty_union]
    exact ⟨rT, hrT⟩

lemma acyclic_insert_source {n : ℕ} {D : Fin n → Fin n → Prop} {T : Finset (Fin n)} {v : Fin n}
    (hv : ¬ D v v) (hT : Acyclic D T) (hno : ∀ w ∈ T, ¬ D w v) : Acyclic D (insert v T) := by
  rw [← Finset.singleton_union]
  exact acyclic_sandwich (acyclic_singleton hv) hT fun s hs t ht => by
    rw [Finset.mem_singleton.mp hs]; exact hno t ht

lemma acyclic_insert_sink {n : ℕ} {D : Fin n → Fin n → Prop} {T : Finset (Fin n)} {v : Fin n}
    (hv : ¬ D v v) (hT : Acyclic D T) (hno : ∀ w ∈ T, ¬ D v w) : Acyclic D (insert v T) := by
  rw [← Finset.union_singleton]
  exact acyclic_sandwich hT (acyclic_singleton hv) fun s hs t ht => by
    rw [Finset.mem_singleton.mp ht]; exact hno s hs

lemma acyclic_card_le_two {n : ℕ} {D : Fin n → Fin n → Prop} {S : Finset (Fin n)}
    (hori : IsOrient D S) (hcard : S.card ≤ 2) : Acyclic D S := by
  classical
  rcases Nat.lt_or_eq_of_le hcard with hlt | h2
  · rcases Nat.eq_zero_or_pos S.card with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]; exact acyclic_empty D
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
      exact acyclic_singleton fun h => hori a (by simp) a (by simp) ⟨h, h⟩
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    have ha : ¬ D a a := fun h => hori a (by simp) a (by simp) ⟨h, h⟩
    have hb : ¬ D b b := fun h => hori b (by simp) b (by simp) ⟨h, h⟩
    by_cases hba : D b a
    · have hnab : ¬ D a b := fun h => hori a (by simp) b (by simp) ⟨h, hba⟩
      exact acyclic_insert_sink ha (acyclic_singleton hb) fun w hw => by
        rw [Finset.mem_singleton.mp hw]; exact hnab
    · exact acyclic_insert_source ha (acyclic_singleton hb) fun w hw => by
        rw [Finset.mem_singleton.mp hw]; exact hba

/-- Every oriented graph on at least `2^k` vertices has an acyclic subset of size `k + 1`. -/
lemma exists_acyclic_pow2 {n : ℕ} {D : Fin n → Fin n → Prop} :
    ∀ k (S : Finset (Fin n)), IsOrient D S → 2 ^ k ≤ S.card →
      ∃ T ⊆ S, T.card = k + 1 ∧ Acyclic D T
  | 0, S, hori, hcard => by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by simpa using hcard)
    exact ⟨{v}, Finset.singleton_subset_iff.mpr hv, Finset.card_singleton v,
      acyclic_singleton fun h => hori v hv v hv ⟨h, h⟩⟩
  | k + 1, S, hori, hcard => by
    classical
    have hpos : 0 < S.card := lt_of_lt_of_le (by positivity) hcard
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    have hvv : ¬ D v v := fun h => hori v hv v hv ⟨h, h⟩
    let S1 := (S.erase v).filter (fun w => ¬ D w v)
    let S2 := (S.erase v).filter (fun w => ¬ D v w)
    have hcov : S.erase v ⊆ S1 ∪ S2 := by
      intro w hw
      have hwS : w ∈ S := Finset.mem_of_mem_erase hw
      have hnot := hori v hv w hwS
      simp only [Finset.mem_union, Finset.mem_filter, S1, S2, hw, true_and]
      tauto
    have hsum : (S.erase v).card ≤ S1.card + S2.card :=
      le_trans (Finset.card_le_card hcov) (Finset.card_union_le S1 S2)
    have herase : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hv
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    by_cases h1 : 2 ^ k ≤ S1.card
    · have hS1_sub : S1 ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      obtain ⟨T, hTS1, hTcard, hTacyc⟩ :=
        exists_acyclic_pow2 k S1 (isOrient_subset hS1_sub hori) h1
      have hv_not : v ∉ T := fun hvT => (Finset.mem_erase.mp (Finset.mem_filter.mp (hTS1 hvT)).1).1 rfl
      refine ⟨insert v T, Finset.insert_subset_iff.mpr ⟨hv, hTS1.trans hS1_sub⟩, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hv_not, hTcard]
      · exact acyclic_insert_source hvv hTacyc fun w hw => (Finset.mem_filter.mp (hTS1 hw)).2
    · have h2 : 2 ^ k ≤ S2.card := by omega
      have hS2_sub : S2 ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      obtain ⟨T, hTS2, hTcard, hTacyc⟩ :=
        exists_acyclic_pow2 k S2 (isOrient_subset hS2_sub hori) h2
      have hv_not : v ∉ T := fun hvT => (Finset.mem_erase.mp (Finset.mem_filter.mp (hTS2 hvT)).1).1 rfl
      refine ⟨insert v T, Finset.insert_subset_iff.mpr ⟨hv, hTS2.trans hS2_sub⟩, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hv_not, hTcard]
      · exact acyclic_insert_sink hvv hTacyc fun w hw => (Finset.mem_filter.mp (hTS2 hw)).2

/-- Every oriented graph on at most 6 vertices is 2-dicolorable. -/
lemma orient_colorable_le_six {n : ℕ} {D : Fin n → Fin n → Prop} {S : Finset (Fin n)}
    (hori : IsOrient D S) (hcard : S.card ≤ 6) : Colorable D S 2 := by
  classical
  by_cases h4 : S.card ≤ 4
  · by_cases h2 : S.card ≤ 2
    · exact colorable_mono Finset.Subset.rfl (by omega : 1 ≤ 2)
        (colorable_one_of_acyclic (acyclic_card_le_two hori h2))
    · obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ S.card)
      have hRcard : (S \ T).card ≤ 2 := by
        rw [Finset.card_sdiff_of_subset hTS, hTcard]; omega
      exact colorable_pull_acyclic (acyclic_card_le_two (isOrient_subset hTS hori) (by omega))
        (colorable_one_of_acyclic (acyclic_card_le_two (isOrient_subset Finset.sdiff_subset hori) hRcard))
  · by_cases h5 : S.card = 5
    · obtain ⟨T, hTS, hTcard, hTacyc⟩ := exists_acyclic_pow2 2 S hori (by omega)
      have hRcard : (S \ T).card ≤ 2 := by
        rw [Finset.card_sdiff_of_subset hTS, hTcard, h5]
      exact colorable_pull_acyclic hTacyc
        (colorable_one_of_acyclic (acyclic_card_le_two (isOrient_subset Finset.sdiff_subset hori) hRcard))
    · have h6 : S.card = 6 := by omega
      -- Sum of in-degrees ≤ 15, so some vertex v ∈ S has in-degree ≤ 2 in S.
      have hex_v : ∃ v ∈ S, (S.filter (fun w => D w v)).card ≤ 2 := by
        by_contra! hall
        have hsum_ge : 18 ≤ ∑ v ∈ S, (S.filter (fun w => D w v)).card := by
          calc 18 = ∑ _v ∈ S, 3 := by simp [h6]
            _ ≤ ∑ v ∈ S, (S.filter (fun w => D w v)).card :=
              Finset.sum_le_sum fun v hv => hall v hv
        -- Double-count in-degrees + out-degrees: for each v ∈ S, d^-(v) + d^+(v) ≤ 5, and ∑ d^- = ∑ d^+!
        have hsum_eq : ∑ v ∈ S, (S.filter (fun w => D w v)).card =
            ∑ v ∈ S, (S.filter (fun w => D v w)).card := by
          simp_rw [Finset.card_filter]
          exact Finset.sum_comm
        have hdeg_le : ∀ v ∈ S, (S.filter (fun w => D w v)).card +
            (S.filter (fun w => D v w)).card ≤ 5 := by
          intro v hv
          have hdisj_io : Disjoint (S.filter (fun w => D w v)) (S.filter (fun w => D v w)) :=
            Finset.disjoint_filter.mpr fun w hw h1 h2 => hori v hv w hw ⟨h2, h1⟩
          have hsub_e : S.filter (fun w => D w v) ∪ S.filter (fun w => D v w) ⊆ S.erase v := by
            intro w hw
            rcases Finset.mem_union.mp hw with h1 | h2
            · exact Finset.mem_erase.mpr ⟨fun heq => hori v hv v hv ⟨heq ▸ (Finset.mem_filter.mp h1).2, heq ▸ (Finset.mem_filter.mp h1).2⟩, (Finset.mem_filter.mp h1).1⟩
            · exact Finset.mem_erase.mpr ⟨fun heq => hori v hv v hv ⟨heq ▸ (Finset.mem_filter.mp h2).2, heq ▸ (Finset.mem_filter.mp h2).2⟩, (Finset.mem_filter.mp h2).1⟩
          calc (S.filter (fun w => D w v)).card + (S.filter (fun w => D v w)).card
              = (S.filter (fun w => D w v) ∪ S.filter (fun w => D v w)).card :=
                (Finset.card_union_of_disjoint hdisj_io).symm
            _ ≤ (S.erase v).card := Finset.card_le_card hsub_e
            _ = 5 := by rw [Finset.card_erase_of_mem hv, h6]
        have htot : ∑ v ∈ S, ((S.filter (fun w => D w v)).card + (S.filter (fun w => D v w)).card) ≤ 30 := by
          calc ∑ v ∈ S, ((S.filter (fun w => D w v)).card + (S.filter (fun w => D v w)).card)
              ≤ ∑ _v ∈ S, 5 := Finset.sum_le_sum hdeg_le
            _ = 30 := by simp [h6]
        rw [Finset.sum_add_distrib, ← hsum_eq] at htot
        omega
      obtain ⟨v, hv, hdin⟩ := hex_v
      have hvv : ¬ D v v := fun h => hori v hv v hv ⟨h, h⟩
      let X := S.filter (fun w => D w v)
      let Y := (S.erase v) \ X
      have hXsub : X ⊆ S.erase v := fun w hw => by
        have hwS := (Finset.mem_filter.mp hw).1
        have hwv := (Finset.mem_filter.mp hw).2
        exact Finset.mem_erase.mpr ⟨fun heq => hvv (heq ▸ hwv), hwS⟩
      have hYcard : 3 ≤ Y.card := by
        have hXle : X.card ≤ 2 := hdin
        have h1 : (S.erase v).card = 5 := by rw [Finset.card_erase_of_mem hv, h6]
        have h2 : Y.card = (S.erase v).card - X.card := Finset.card_sdiff_of_subset hXsub
        omega
      -- If Y.card ≥ 4, pull acyclic 3-set in Y + v → acyclic 4-set, leaving ≤ 2!
      by_cases hY4 : 4 ≤ Y.card
      · have hYsub : Y ⊆ S := Finset.sdiff_subset.trans (Finset.erase_subset _ _)
        obtain ⟨T, hTY, hTcard, hTacyc⟩ := exists_acyclic_pow2 2 Y (isOrient_subset hYsub hori) hY4
        have hv_not : v ∉ T := fun hvT => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hTY hvT)).1).1 rfl
        have hT4_acyc : Acyclic D (insert v T) :=
          acyclic_insert_source hvv hTacyc fun w hw => by
            have hwY := hTY hw
            have hwS := hYsub hwY
            have hnotX := (Finset.mem_sdiff.mp hwY).2
            exact fun hdv => hnotX (Finset.mem_filter.mpr ⟨hwS, hdv⟩)
        have hT4_sub : insert v T ⊆ S := Finset.insert_subset_iff.mpr ⟨hv, hTY.trans hYsub⟩
        have hRcard : (S \ insert v T).card ≤ 2 := by
          rw [Finset.card_sdiff_of_subset hT4_sub, Finset.card_insert_of_notMem hv_not, hTcard, h6]
        exact colorable_pull_acyclic hT4_acyc
          (colorable_one_of_acyclic (acyclic_card_le_two (isOrient_subset Finset.sdiff_subset hori) hRcard))
      · -- Now Y.card = 3 and X.card = 2!
        have hY3 : Y.card = 3 := by omega
        have hX2 : X.card = 2 := by
          have h1 : (S.erase v).card = 5 := by rw [Finset.card_erase_of_mem hv, h6]
          have h2 : Y.card = (S.erase v).card - X.card := Finset.card_sdiff_of_subset hXsub
          omega
        have hYsub : Y ⊆ S := Finset.sdiff_subset.trans (Finset.erase_subset _ _)
        have hXsubS : X ⊆ S := Finset.filter_subset _ _
        have hnoYv : ∀ w ∈ Y, ¬ D w v := fun w hw hdv =>
          (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨hYsub hw, hdv⟩)
        -- Obtain elements X = {x, y} with ¬ D y x, and Y = {a, b, c}
        obtain ⟨x0, y0, hxy0, hXeq0⟩ := Finset.card_eq_two.mp hX2
        have ⟨x, y, hxy, hXeq, hnyx⟩ : ∃ x y, x ≠ y ∧ X = {x, y} ∧ ¬ D y x := by
          by_cases h : D y0 x0
          · exact ⟨y0, x0, hxy0.symm, by rw [hXeq0, Finset.pair_comm], fun h2 =>
              hori x0 (hXsubS (by rw [hXeq0]; simp)) y0 (hXsubS (by rw [hXeq0]; simp)) ⟨h2, h⟩⟩
          · exact ⟨x0, y0, hxy0, hXeq0, h⟩
        have hxS : x ∈ S := hXsubS (by rw [hXeq]; simp)
        have hyS : y ∈ S := hXsubS (by rw [hXeq]; simp)
        have hxv : D x v := (Finset.mem_filter.mp (by rw [hXeq]; simp : x ∈ X)).2
        have hyv : D y v := (Finset.mem_filter.mp (by rw [hXeq]; simp : y ∈ X)).2
        have hxx : ¬ D x x := fun h => hori x hxS x hxS ⟨h, h⟩
        have hyy : ¬ D y y := fun h => hori y hyS y hyS ⟨h, h⟩
        -- Helper: if ∃ w ∈ Y, Acyclic D (insert w X), then S \ insert w X has v + 2 elements of Y, which is acyclic!
        by_cases hgood : ∃ w ∈ Y, Acyclic D (insert w X)
        · obtain ⟨w, hwY, hXw⟩ := hgood
          have hR_eq : S \ insert w X = insert v (Y.erase w) := by
            ext z
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨hzS, hnot⟩
              push Not at hnot
              by_cases hzv : z = v
              · exact Or.inl hzv
              · exact Or.inr ⟨hnot.1, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzv, hzS⟩, hnot.2⟩⟩
            · rintro (rfl | ⟨hzw, hzY⟩)
              · refine ⟨hv, ?_⟩
                rintro (hvw | hvX)
                · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hwY).1).1 hvw.symm
                · exact hvv (Finset.mem_filter.mp hvX).2
              · have hzS := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hzY).1).2
                have hnotX := (Finset.mem_sdiff.mp hzY).2
                exact ⟨hzS, by rintro (rfl | hzX); exact hzw rfl; exact hnotX hzX⟩
          have hYw_card : (Y.erase w).card = 2 := by rw [Finset.card_erase_of_mem hwY, hY3]
          have hYw_acyc : Acyclic D (Y.erase w) :=
            acyclic_card_le_two (isOrient_subset ((Finset.erase_subset _ _).trans hYsub) hori) (by omega)
          have hR_acyc : Acyclic D (S \ insert w X) := by
            rw [hR_eq]
            exact acyclic_insert_source hvv hYw_acyc fun u hu => hnoYv u (Finset.mem_of_mem_erase hu)
          exact colorable_pull_acyclic hXw (colorable_one_of_acyclic hR_acyc)
        · -- Otherwise, for EVERY w ∈ Y, ¬ Acyclic D (insert w X), so D y w ∧ D w x (hence ¬ D w y)!
          push Not at hgood
          have hwy : ∀ w ∈ Y, ¬ D w y := by
            intro w hwY hdw
            apply hgood w hwY
            have hwS := hYsub hwY
            have hww : ¬ D w w := fun h => hori w hwS w hwS ⟨h, h⟩
            have hnyw : ¬ D y w := fun h => hori y hyS w hwS ⟨h, hdw⟩
            -- y has no outgoing edges to {x, w}!
            have h_eq : insert w X = insert y {x, w} := by
              rw [hXeq]; ext z; simp; tauto
            rw [h_eq]
            refine acyclic_insert_sink hyy
              (acyclic_card_le_two (isOrient_subset (by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl; exact hxS; exact hwS) hori)
                (Finset.card_le_two)) ?_
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact hnyx
            · exact hnyw
          -- Now pick any w0 ∈ Y; Y.erase w0 has size 2 (acyclic!), v has no incoming from Y.erase w0,
          -- and y has no incoming from insert v (Y.erase w0) (since D y v ⇒ ¬ D v y, and ∀ w ∈ Y, ¬ D w y)!
          obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
          have hYw_acyc : Acyclic D (Y.erase w0) :=
            acyclic_card_le_two (isOrient_subset ((Finset.erase_subset _ _).trans hYsub) hori)
              (by rw [Finset.card_erase_of_mem hw0, hY3])
          have hvY_acyc : Acyclic D (insert v (Y.erase w0)) :=
            acyclic_insert_source hvv hYw_acyc fun u hu => hnoYv u (Finset.mem_of_mem_erase hu)
          have hT4_acyc : Acyclic D (insert y (insert v (Y.erase w0))) := by
            refine acyclic_insert_source hyy hvY_acyc fun u hu => ?_
            rcases Finset.mem_insert.mp hu with huv | hu'
            · rw [huv]; exact fun hvy => hori y hyS v hv ⟨hyv, hvy⟩
            · exact hwy u (Finset.mem_of_mem_erase hu')
          have hR_sub : S \ insert y (insert v (Y.erase w0)) ⊆ {x, w0} := by
            intro z hz
            obtain ⟨hzS, hnot⟩ := Finset.mem_sdiff.mp hz
            simp only [Finset.mem_insert, Finset.mem_erase, not_or] at hnot
            obtain ⟨hzy, hzv, hnotYw⟩ := hnot
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_cases hzx : z = x
            · exact Or.inl hzx
            · right
              by_contra hzw0
              apply hnotYw
              refine ⟨hzw0, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzv, hzS⟩, ?_⟩⟩
              intro hzX
              rw [hXeq] at hzX
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzX
              rcases hzX with rfl | rfl <;> contradiction
          have hR_acyc : Acyclic D (S \ insert y (insert v (Y.erase w0))) :=
            acyclic_card_le_two (isOrient_subset Finset.sdiff_subset hori)
              (le_trans (Finset.card_le_card hR_sub) Finset.card_le_two)
          exact colorable_pull_acyclic hT4_acyc (colorable_one_of_acyclic hR_acyc)

/-- Elementary tournament/oriented-graph coloring upper bound `g(m)`. -/
def gBound (m : ℕ) : ℕ :=
  if m = 0 then 0
  else if m ≤ 2 then 1
  else if m ≤ 6 then 2
  else if m ≤ 10 then 3
  else if m ≤ 14 then 4
  else if m ≤ 19 then 5
  else if m ≤ 24 then 6
  else if m ≤ 29 then 7
  else if m ≤ 34 then 8
  else 9 + (m - 35) / 6

lemma six_mul_gBound_le (m : ℕ) : 6 * gBound m ≤ m + 19 := by
  unfold gBound
  split_ifs <;> omega

lemma gBound_step4 : ∀ m < 16, 8 ≤ m → gBound (m - 4) + 1 ≤ gBound m := by decide
lemma gBound_step5 : ∀ m < 35, 16 ≤ m → gBound (m - 5) + 1 ≤ gBound m := by decide
lemma gBound_step6_small : ∀ m < 41, 35 ≤ m → gBound (m - 6) + 1 ≤ gBound m := by decide

lemma gBound_step6 {m : ℕ} (hm : 35 ≤ m) : gBound (m - 6) + 1 ≤ gBound m := by
  by_cases h41 : m < 41
  · exact gBound_step6_small m h41 hm
  · have h1 : gBound m = 9 + (m - 35) / 6 := by
      unfold gBound; simp only [show ¬ m = 0 by omega, show ¬ m ≤ 2 by omega,
        show ¬ m ≤ 6 by omega, show ¬ m ≤ 10 by omega, show ¬ m ≤ 14 by omega,
        show ¬ m ≤ 19 by omega, show ¬ m ≤ 24 by omega, show ¬ m ≤ 29 by omega,
        show ¬ m ≤ 34 by omega, ↓reduceIte]
    have h2 : gBound (m - 6) = 9 + (m - 6 - 35) / 6 := by
      unfold gBound; simp only [show ¬ m - 6 = 0 by omega, show ¬ m - 6 ≤ 2 by omega,
        show ¬ m - 6 ≤ 6 by omega, show ¬ m - 6 ≤ 10 by omega, show ¬ m - 6 ≤ 14 by omega,
        show ¬ m - 6 ≤ 19 by omega, show ¬ m - 6 ≤ 24 by omega, show ¬ m - 6 ≤ 29 by omega,
        show ¬ m - 6 ≤ 34 by omega, ↓reduceIte]
    omega

lemma orient_colorable_gBound {n : ℕ} {D : Fin n → Fin n → Prop} :
    ∀ m (S : Finset (Fin n)), IsOrient D S → S.card = m → Colorable D S (gBound m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S hori hcard
    by_cases h0 : m = 0
    · subst h0
      rw [Finset.card_eq_zero.mp hcard]
      exact colorable_empty D
    · by_cases h2 : m ≤ 2
      · have hg : gBound m = 1 := by unfold gBound; simp [h0, h2]
        rw [hg]
        exact colorable_one_of_acyclic (acyclic_card_le_two hori (by omega))
      · by_cases h6 : m ≤ 6
        · have hg : gBound m = 2 := by unfold gBound; simp [h0, h2, h6]
          rw [hg]
          exact orient_colorable_le_six hori (by omega)
        · by_cases h15 : m ≤ 15
          · -- Pull acyclic 4-set (if m ≥ 8) or acyclic 3-set (if m = 7)!
            by_cases h7 : m = 7
            · obtain ⟨T, hTS, hTcard, hTacyc⟩ := exists_acyclic_pow2 2 S hori (by omega)
              have hRcard : (S \ T).card = 4 := by rw [Finset.card_sdiff_of_subset hTS, hTcard, hcard, h7]
              have hR := ih 4 (by omega) (S \ T) (isOrient_subset Finset.sdiff_subset hori) hRcard
              have hg : gBound m = gBound 4 + 1 := by subst h7; decide
              rw [hg]
              exact colorable_pull_acyclic hTacyc hR
            · obtain ⟨T, hTS, hTcard, hTacyc⟩ := exists_acyclic_pow2 3 S hori (by omega)
              have hRcard : (S \ T).card = m - 4 := by rw [Finset.card_sdiff_of_subset hTS, hTcard, hcard]
              have hR := ih (m - 4) (by omega) (S \ T) (isOrient_subset Finset.sdiff_subset hori) hRcard
              have hg : gBound (m - 4) + 1 ≤ gBound m := gBound_step4 m (by omega) (by omega)
              exact colorable_mono Finset.Subset.rfl hg (colorable_pull_acyclic hTacyc hR)
          · by_cases h34 : m ≤ 34
            · -- m ∈ [16, 34]: pull acyclic 5-set!
              obtain ⟨T, hTS, hTcard, hTacyc⟩ := exists_acyclic_pow2 4 S hori (by omega)
              have hRcard : (S \ T).card = m - 5 := by rw [Finset.card_sdiff_of_subset hTS, hTcard, hcard]
              have hR := ih (m - 5) (by omega) (S \ T) (isOrient_subset Finset.sdiff_subset hori) hRcard
              have hg : gBound (m - 5) + 1 ≤ gBound m := gBound_step5 m (by omega) (by omega)
              exact colorable_mono Finset.Subset.rfl hg (colorable_pull_acyclic hTacyc hR)
            · -- m ≥ 35: pull acyclic 6-set!
              obtain ⟨T, hTS, hTcard, hTacyc⟩ := exists_acyclic_pow2 5 S hori (by omega)
              have hRcard : (S \ T).card = m - 6 := by rw [Finset.card_sdiff_of_subset hTS, hTcard, hcard]
              have hR := ih (m - 6) (by omega) (S \ T) (isOrient_subset Finset.sdiff_subset hori) hRcard
              have hg : gBound (m - 6) + 1 ≤ gBound m := gBound_step6 (by omega)
              exact colorable_mono Finset.Subset.rfl hg (colorable_pull_acyclic hTacyc hR)

open Classical in
/-- Cross-part Move B: 1 vertex from `A` + `k + 1` vertices from `B` whenever `2^k ≤ (|B| - d + 1)/2`. -/
lemma exists_cross_one {n : ℕ} {D : Fin n → Fin n → Prop} {A B : Finset (Fin n)} {d k : ℕ}
    (_ : Disjoint A B) (hAori : IsOrient D A) (hBori : IsOrient D B)
    (hdig : ∀ a ∈ A, (B.filter (fun w => D a w ∧ D w a)).card ≤ d)
    (hAne : 1 ≤ A.card) (hk : 2 ^ k ≤ (B.card - d + 1) / 2) :
    ∃ (a : Fin n) (T : Finset (Fin n)), a ∈ A ∧ T ⊆ B ∧ T.card = k + 1 ∧ Acyclic D (insert a T) := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hAne
  have haa : ¬ D a a := fun h => hAori a ha a ha ⟨h, h⟩
  let B' := B.filter (fun w => ¬ (D a w ∧ D w a))
  have hB'card : B.card - d ≤ B'.card := by
    have hdisj_f : Disjoint (B.filter (fun w => D a w ∧ D w a)) B' :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion_f : B.filter (fun w => D a w ∧ D w a) ∪ B' = B := by
      ext w; simp only [Finset.mem_union, Finset.mem_filter, B']; tauto
    have h1 : (B.filter (fun w => D a w ∧ D w a)).card + B'.card = B.card := by
      rw [← Finset.card_union_of_disjoint hdisj_f, hunion_f]
    have h2 := hdig a ha
    omega
  let B1 := B'.filter (fun w => ¬ D w a)
  let B2 := B'.filter (fun w => ¬ D a w)
  have hcov : B' ⊆ B1 ∪ B2 := by
    intro w hw
    have hnd := (Finset.mem_filter.mp hw).2
    simp only [Finset.mem_union, Finset.mem_filter, B1, B2, hw, true_and]
    tauto
  have hsum : B'.card ≤ B1.card + B2.card :=
    le_trans (Finset.card_le_card hcov) (Finset.card_union_le B1 B2)
  have hB'sub : B' ⊆ B := Finset.filter_subset _ _
  by_cases h1 : 2 ^ k ≤ B1.card
  · have hsub1 : B1 ⊆ B := (Finset.filter_subset _ _).trans hB'sub
    obtain ⟨T, hTB1, hTcard, hTacyc⟩ := exists_acyclic_pow2 k B1 (isOrient_subset hsub1 hBori) h1
    refine ⟨a, T, ha, hTB1.trans hsub1, hTcard,
      acyclic_insert_source haa hTacyc fun w hw => (Finset.mem_filter.mp (hTB1 hw)).2⟩
  · have h2 : 2 ^ k ≤ B2.card := by omega
    have hsub2 : B2 ⊆ B := (Finset.filter_subset _ _).trans hB'sub
    obtain ⟨T, hTB2, hTcard, hTacyc⟩ := exists_acyclic_pow2 k B2 (isOrient_subset hsub2 hBori) h2
    refine ⟨a, T, ha, hTB2.trans hsub2, hTcard,
      acyclic_insert_sink haa hTacyc fun w hw => (Finset.mem_filter.mp (hTB2 hw)).2⟩

open Classical in
/-- Cross-part Move C: 2 vertices from `A` + `k + 1` vertices from `B` whenever `4 ≤ |A|` and
`2^k ≤ ((|B| - 3*d + 1)/2 + 2)/3`. -/
lemma exists_cross_two {n : ℕ} {D : Fin n → Fin n → Prop} {A B : Finset (Fin n)} {d k : ℕ}
    (hdisj : Disjoint A B) (hAori : IsOrient D A) (hBori : IsOrient D B)
    (hsemi : IsSemi D (A ∪ B))
    (hdig : ∀ a ∈ A, (B.filter (fun w => D a w ∧ D w a)).card ≤ d)
    (hA4 : 4 ≤ A.card) (hk : 2 ^ k ≤ ((B.card - 3 * d + 1) / 2 + 2) / 3) :
    ∃ (S : Finset (Fin n)) (T : Finset (Fin n)),
      S ⊆ A ∧ S.card = 2 ∧ T ⊆ B ∧ T.card = k + 1 ∧ Acyclic D (S ∪ T) := by
  classical
  -- Get an acyclic 3-set {a₁, a₂, a₃} ⊆ A ordered by r a₁ < r a₂ < r a₃
  obtain ⟨P, hPA, hPcard, ⟨r, hr⟩⟩ := exists_acyclic_pow2 2 A hAori hA4
  obtain ⟨u1, u2, u3, h12, h13, h23, hPeq⟩ := Finset.card_eq_three.mp hPcard
  -- Sort {u1, u2, u3} by r into a1, a2, a3 with r a1 ≤ r a2 ≤ r a3 (actually distinct pairs have ¬ D a_j a_i for i < j!)
  -- Even simpler: pick min and max of P under r!
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a1, ha1P, ha1_min⟩ := P.exists_min_image r hPne
  have hP1_ne : (P.erase a1).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha1P, hPcard]; omega)
  obtain ⟨a2, ha2P1, ha2_min⟩ := (P.erase a1).exists_min_image r hP1_ne
  have ha2P : a2 ∈ P := Finset.mem_of_mem_erase ha2P1
  have ha12 : a1 ≠ a2 := (Finset.mem_erase.mp ha2P1).1.symm
  have hP2_ne : ((P.erase a1).erase a2).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem ha2P1, Finset.card_erase_of_mem ha1P, hPcard]; omega)
  obtain ⟨a3, ha3P2⟩ := hP2_ne
  have ha3P1 : a3 ∈ P.erase a1 := Finset.mem_of_mem_erase ha3P2
  have ha3P : a3 ∈ P := Finset.mem_of_mem_erase ha3P1
  have ha23 : a2 ≠ a3 := (Finset.mem_erase.mp ha3P2).1.symm
  have hno21 : ¬ D a2 a1 := fun h => not_lt_of_ge (ha1_min a2 ha2P) (hr a2 ha2P a1 ha1P h)
  have hno32 : ¬ D a3 a2 := fun h => not_lt_of_ge (ha2_min a3 ha3P1) (hr a3 ha3P a2 ha2P h)
  -- Remove digon neighbors of a1, a2, a3 from B
  let D1 := B.filter (fun w => D a1 w ∧ D w a1)
  let D2 := B.filter (fun w => D a2 w ∧ D w a2)
  let D3 := B.filter (fun w => D a3 w ∧ D w a3)
  let B0 := B \ ((D1 ∪ D2) ∪ D3)
  have hB0_card : B.card - 3 * d ≤ B0.card := by
    have h1 : B0.card + (B ∩ ((D1 ∪ D2) ∪ D3)).card = B.card :=
      Finset.card_sdiff_add_card_inter B ((D1 ∪ D2) ∪ D3)
    have h2 : (B ∩ ((D1 ∪ D2) ∪ D3)).card ≤ D1.card + D2.card + D3.card := by
      calc (B ∩ ((D1 ∪ D2) ∪ D3)).card ≤ ((D1 ∪ D2) ∪ D3).card := Finset.card_le_card Finset.inter_subset_right
        _ ≤ (D1 ∪ D2).card + D3.card := Finset.card_union_le _ _
        _ ≤ D1.card + D2.card + D3.card := by linarith [Finset.card_union_le D1 D2]
    have hd1 : D1.card ≤ d := hdig a1 (hPA ha1P)
    have hd2 : D2.card ≤ d := hdig a2 (hPA ha2P)
    have hd3 : D3.card ≤ d := hdig a3 (hPA ha3P)
    omega
  have hB0_sub : B0 ⊆ B := Finset.sdiff_subset
  have hB0_nd1 : ∀ w ∈ B0, ¬ (D a1 w ∧ D w a1) := fun w hw h =>
    (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hB0_sub hw, h⟩)))
  have hB0_nd2 : ∀ w ∈ B0, ¬ (D a2 w ∧ D w a2) := fun w hw h =>
    (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hB0_sub hw, h⟩)))
  have hB0_nd3 : ∀ w ∈ B0, ¬ (D a3 w ∧ D w a3) := fun w hw h =>
    (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hB0_sub hw, h⟩))
  let G1 := B0.filter (fun w => ¬ (D a2 w ∧ D w a1))
  let G2 := B0.filter (fun w => ¬ (D a3 w ∧ D w a2))
  have hGcov : B0 ⊆ G1 ∪ G2 := by
    intro w hw
    have hnd2 := hB0_nd2 w hw
    simp only [Finset.mem_union, Finset.mem_filter, G1, G2, hw, true_and]
    tauto
  have hGsum : B0.card ≤ G1.card + G2.card :=
    le_trans (Finset.card_le_card hGcov) (Finset.card_union_le G1 G2)
  -- Helper for a pair (x, y) ∈ A × A with x ≠ y, ¬ D y x, and G ⊆ B0 avoiding both digons and (D y w ∧ D w x)
  have hpair : ∀ (x y : Fin n) (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) (hnyx : ¬ D y x)
      (G : Finset (Fin n)) (hGB : G ⊆ B)
      (hndx : ∀ w ∈ G, ¬ (D x w ∧ D w x)) (hndy : ∀ w ∈ G, ¬ (D y w ∧ D w y))
      (hgood : ∀ w ∈ G, ¬ (D y w ∧ D w x))
      (hGcard : (B.card - 3 * d + 1) / 2 ≤ G.card),
      ∃ (S : Finset (Fin n)) (T : Finset (Fin n)),
        S ⊆ A ∧ S.card = 2 ∧ T ⊆ B ∧ T.card = k + 1 ∧ Acyclic D (S ∪ T) := by
    intro x y hx hy hxy hnyx G hGB hndx hndy hgood hGcard
    let W1 := G.filter (fun w => ¬ D w x ∧ ¬ D w y)
    let W2 := G.filter (fun w => ¬ D x w ∧ ¬ D y w)
    let W3 := G.filter (fun w => ¬ D w x ∧ ¬ D y w)
    have hWcov : G ⊆ (W1 ∪ W2) ∪ W3 := by
      intro w hw
      have hwx : x ≠ w := fun heq => Finset.disjoint_left.mp hdisj hx (heq ▸ hGB hw)
      have hwy : y ≠ w := fun heq => Finset.disjoint_left.mp hdisj hy (heq ▸ hGB hw)
      have hsemx := hsemi x (Finset.mem_union_left _ hx) w (Finset.mem_union_right _ (hGB hw)) hwx
      have hsemy := hsemi y (Finset.mem_union_left _ hy) w (Finset.mem_union_right _ (hGB hw)) hwy
      have h1 := hndx w hw
      have h2 := hndy w hw
      have h3 := hgood w hw
      simp only [Finset.mem_union, Finset.mem_filter, W1, W2, W3, hw, true_and]
      tauto
    have hWsum : G.card ≤ W1.card + W2.card + W3.card := by
      calc G.card ≤ ((W1 ∪ W2) ∪ W3).card := Finset.card_le_card hWcov
        _ ≤ (W1 ∪ W2).card + W3.card := Finset.card_union_le _ _
        _ ≤ W1.card + W2.card + W3.card := by linarith [Finset.card_union_le W1 W2]
    have hSsub : ({x, y} : Finset (Fin n)) ⊆ A := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl; exact hx; exact hy
    have hScard : ({x, y} : Finset (Fin n)).card = 2 := Finset.card_pair hxy
    have hSacyc : Acyclic D {x, y} := acyclic_card_le_two (isOrient_subset hSsub hAori) (by omega)
    have hxx : ¬ D x x := fun h => hAori x hx x hx ⟨h, h⟩
    have hyy : ¬ D y y := fun h => hAori y hy y hy ⟨h, h⟩
    by_cases hw1 : 2 ^ k ≤ W1.card
    · have hsub1 : W1 ⊆ B := (Finset.filter_subset _ _).trans hGB
      obtain ⟨T, hTW, hTcard, hTacyc⟩ := exists_acyclic_pow2 k W1 (isOrient_subset hsub1 hBori) hw1
      refine ⟨{x, y}, T, hSsub, hScard, hTW.trans hsub1, hTcard,
        acyclic_sandwich hSacyc hTacyc fun s hs t ht => ?_⟩
      have htW := (Finset.mem_filter.mp (hTW ht)).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl; exact htW.1; exact htW.2
    · by_cases hw2 : 2 ^ k ≤ W2.card
      · have hsub2 : W2 ⊆ B := (Finset.filter_subset _ _).trans hGB
        obtain ⟨T, hTW, hTcard, hTacyc⟩ := exists_acyclic_pow2 k W2 (isOrient_subset hsub2 hBori) hw2
        refine ⟨{x, y}, T, hSsub, hScard, hTW.trans hsub2, hTcard, ?_⟩
        rw [Finset.union_comm]
        refine acyclic_sandwich hTacyc hSacyc fun t ht s hs => ?_
        have htW := (Finset.mem_filter.mp (hTW ht)).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl; exact htW.1; exact htW.2
      · have hw3 : 2 ^ k ≤ W3.card := by omega
        have hsub3 : W3 ⊆ B := (Finset.filter_subset _ _).trans hGB
        obtain ⟨T, hTW, hTcard, hTacyc⟩ := exists_acyclic_pow2 k W3 (isOrient_subset hsub3 hBori) hw3
        refine ⟨{x, y}, T, hSsub, hScard, hTW.trans hsub3, hTcard, ?_⟩
        -- Order: {x} then T then {y}
        have h_eq : ({x, y} : Finset (Fin n)) ∪ T = insert x (insert y T) := by
          ext z; simp
        rw [h_eq]
        have hyT : Acyclic D (insert y T) :=
          acyclic_insert_sink hyy hTacyc fun t ht => (Finset.mem_filter.mp (hTW ht)).2.2
        refine acyclic_insert_source hxx hyT fun u hu => ?_
        rcases Finset.mem_insert.mp hu with rfl | huT
        · exact hnyx
        · exact (Finset.mem_filter.mp (hTW huT)).2.1
  by_cases hg1 : (B.card - 3 * d + 1) / 2 ≤ G1.card
  · exact hpair a1 a2 (hPA ha1P) (hPA ha2P) ha12 hno21 G1
      ((Finset.filter_subset _ _).trans hB0_sub)
      (fun w hw => hB0_nd1 w (Finset.mem_of_mem_filter w hw))
      (fun w hw => hB0_nd2 w (Finset.mem_of_mem_filter w hw))
      (fun w hw => (Finset.mem_filter.mp hw).2) hg1
  · have hg2 : (B.card - 3 * d + 1) / 2 ≤ G2.card := by omega
    exact hpair a2 a3 (hPA ha2P) (hPA ha3P) ha23 hno32 G2
      ((Finset.filter_subset _ _).trans hB0_sub)
      (fun w hw => hB0_nd2 w (Finset.mem_of_mem_filter w hw))
      (fun w hw => hB0_nd3 w (Finset.mem_of_mem_filter w hw))
      (fun w hw => (Finset.mem_filter.mp hw).2) hg2

/-- Legal 1-color reduction step from `(a, b_)` with max digon degree `≤ d` to `(na, nb)`. -/
def validStep (a b_ d na nb : ℕ) : Bool :=
  -- Pull transitive k-set from A or B
  (a ≥ 4 && na == a - 3 && nb == b_) ||
  (b_ ≥ 4 && na == a && nb == b_ - 3) ||
  (a ≥ 8 && na == a - 4 && nb == b_) ||
  (b_ ≥ 8 && na == a && nb == b_ - 4) ||
  (a ≥ 16 && na == a - 5 && nb == b_) ||
  (b_ ≥ 16 && na == a && nb == b_ - 5) ||
  (a ≥ 32 && na == a - 6 && nb == b_) ||
  (b_ ≥ 32 && na == a && nb == b_ - 6) ||
  -- Move B from A to B: (a-1, b_-k) where 2^(k-1) ≤ (b_ - d + 1) / 2
  (a ≥ 1 && b_ ≥ 1 && 1 ≤ (b_ - d + 1) / 2 && na == a - 1 && nb == b_ - 1) ||
  (a ≥ 1 && b_ ≥ 2 && 2 ≤ (b_ - d + 1) / 2 && na == a - 1 && nb == b_ - 2) ||
  (a ≥ 1 && b_ ≥ 3 && 4 ≤ (b_ - d + 1) / 2 && na == a - 1 && nb == b_ - 3) ||
  (a ≥ 1 && b_ ≥ 4 && 8 ≤ (b_ - d + 1) / 2 && na == a - 1 && nb == b_ - 4) ||
  (a ≥ 1 && b_ ≥ 5 && 16 ≤ (b_ - d + 1) / 2 && na == a - 1 && nb == b_ - 5) ||
  -- Move B from B to A: (a-k, b_-1) where 2^(k-1) ≤ (a - d + 1) / 2
  (b_ ≥ 1 && a ≥ 1 && 1 ≤ (a - d + 1) / 2 && na == a - 1 && nb == b_ - 1) ||
  (b_ ≥ 1 && a ≥ 2 && 2 ≤ (a - d + 1) / 2 && na == a - 2 && nb == b_ - 1) ||
  (b_ ≥ 1 && a ≥ 3 && 4 ≤ (a - d + 1) / 2 && na == a - 3 && nb == b_ - 1) ||
  (b_ ≥ 1 && a ≥ 4 && 8 ≤ (a - d + 1) / 2 && na == a - 4 && nb == b_ - 1) ||
  (b_ ≥ 1 && a ≥ 5 && 16 ≤ (a - d + 1) / 2 && na == a - 5 && nb == b_ - 1) ||
  -- Move C from A to B: (a-2, b_-k) where 4 ≤ a and 2^(k-1) ≤ ((b_ - 3*d + 1)/2 + 2)/3
  (a ≥ 4 && b_ ≥ 1 && 1 ≤ ((b_ - 3 * d + 1) / 2 + 2) / 3 && na == a - 2 && nb == b_ - 1) ||
  (a ≥ 4 && b_ ≥ 2 && 2 ≤ ((b_ - 3 * d + 1) / 2 + 2) / 3 && na == a - 2 && nb == b_ - 2) ||
  (a ≥ 4 && b_ ≥ 3 && 4 ≤ ((b_ - 3 * d + 1) / 2 + 2) / 3 && na == a - 2 && nb == b_ - 3) ||
  (a ≥ 4 && b_ ≥ 4 && 8 ≤ ((b_ - 3 * d + 1) / 2 + 2) / 3 && na == a - 2 && nb == b_ - 4) ||
  -- Move C from B to A: (a-k, b_-2) where 4 ≤ b_ and 2^(k-1) ≤ ((a - 3*d + 1)/2 + 2)/3
  (b_ ≥ 4 && a ≥ 1 && 1 ≤ ((a - 3 * d + 1) / 2 + 2) / 3 && na == a - 1 && nb == b_ - 2) ||
  (b_ ≥ 4 && a ≥ 2 && 2 ≤ ((a - 3 * d + 1) / 2 + 2) / 3 && na == a - 2 && nb == b_ - 2) ||
  (b_ ≥ 4 && a ≥ 3 && 4 ≤ ((a - 3 * d + 1) / 2 + 2) / 3 && na == a - 3 && nb == b_ - 2) ||
  (b_ ≥ 4 && a ≥ 4 && 8 ≤ ((a - 3 * d + 1) / 2 + 2) / 3 && na == a - 4 && nb == b_ - 2)

open Classical in
lemma validStep_sound {n : ℕ} {D : Fin n → Fin n → Prop} {A B : Finset (Fin n)} {d na nb : ℕ}
    (hdisj : Disjoint A B) (hAori : IsOrient D A) (hBori : IsOrient D B)
    (hsemi : IsSemi D (A ∪ B))
    (hdigA : ∀ a ∈ A, (B.filter (fun w => D a w ∧ D w a)).card ≤ d)
    (hdigB : ∀ b ∈ B, (A.filter (fun w => D b w ∧ D w b)).card ≤ d)
    (hstep : validStep A.card B.card d na nb = true) :
    ∃ A' B' : Finset (Fin n), A' ⊆ A ∧ B' ⊆ B ∧ A'.card = na ∧ B'.card = nb ∧
      Acyclic D ((A \ A') ∪ (B \ B')) := by
  classical
  -- Helper lemmas for the 4 move families
  have pullA : ∀ k, 2 ^ k ≤ A.card → na = A.card - (k + 1) → nb = B.card →
      ∃ A' B' : Finset (Fin n), A' ⊆ A ∧ B' ⊆ B ∧ A'.card = na ∧ B'.card = nb ∧
        Acyclic D ((A \ A') ∪ (B \ B')) := by
    intro k hk hna hnb
    obtain ⟨T, hTA, hTcard, hTacyc⟩ := exists_acyclic_pow2 k A hAori hk
    refine ⟨A \ T, B, Finset.sdiff_subset, Finset.Subset.rfl, ?_, hnb.symm, ?_⟩
    · rw [Finset.card_sdiff_of_subset hTA, hTcard, hna]
    · rw [Finset.sdiff_self, Finset.union_empty, Finset.sdiff_sdiff_eq_self hTA]
      exact hTacyc
  have pullB : ∀ k, 2 ^ k ≤ B.card → na = A.card → nb = B.card - (k + 1) →
      ∃ A' B' : Finset (Fin n), A' ⊆ A ∧ B' ⊆ B ∧ A'.card = na ∧ B'.card = nb ∧
        Acyclic D ((A \ A') ∪ (B \ B')) := by
    intro k hk hna hnb
    obtain ⟨T, hTB, hTcard, hTacyc⟩ := exists_acyclic_pow2 k B hBori hk
    refine ⟨A, B \ T, Finset.Subset.rfl, Finset.sdiff_subset, hna.symm, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset hTB, hTcard, hnb]
    · rw [Finset.sdiff_self, Finset.empty_union, Finset.sdiff_sdiff_eq_self hTB]
      exact hTacyc
  have cross1AB : ∀ k, 1 ≤ A.card → 2 ^ k ≤ (B.card - d + 1) / 2 →
      na = A.card - 1 → nb = B.card - (k + 1) →
      ∃ A' B' : Finset (Fin n), A' ⊆ A ∧ B' ⊆ B ∧ A'.card = na ∧ B'.card = nb ∧
        Acyclic D ((A \ A') ∪ (B \ B')) := by
    intro k hA1 hk hna hnb
    obtain ⟨a, T, haA, hTB, hTcard, hacyc⟩ :=
      exists_cross_one hdisj hAori hBori hdigA hA1 hk
    refine ⟨A.erase a, B \ T, Finset.erase_subset _ _, Finset.sdiff_subset, ?_, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem haA, hna]
    · rw [Finset.card_sdiff_of_subset hTB, hTcard, hnb]
    · rw [Finset.sdiff_sdiff_eq_self hTB]
      have h1 : A \ A.erase a = {a} := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hzA, hnot⟩; by_contra hza; exact hnot ⟨hza, hzA⟩
        · rintro rfl; exact ⟨haA, fun h => h.1 rfl⟩
      rw [h1, Finset.singleton_union]; exact hacyc
  have cross1BA : ∀ k, 1 ≤ B.card → 2 ^ k ≤ (A.card - d + 1) / 2 →
      na = A.card - (k + 1) → nb = B.card - 1 →
      ∃ A' B' : Finset (Fin n), A' ⊆ A ∧ B' ⊆ B ∧ A'.card = na ∧ B'.card = nb ∧
        Acyclic D ((A \ A') ∪ (B \ B')) := by
    intro k hB1 hk hna hnb
    obtain ⟨b, T, hbB, hTA, hTcard, hacyc⟩ :=
      exists_cross_one hdisj.symm hBori hAori hdigB hB1 hk
    refine ⟨A \ T, B.erase b, Finset.sdiff_subset, Finset.erase_subset _ _, ?_, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset hTA, hTcard, hna]
    · rw [Finset.card_erase_of_mem hbB, hnb]
    · rw [Finset.sdiff_sdiff_eq_self hTA]
      have h1 : B \ B.erase b = {b} := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hzB, hnot⟩; by_contra hzb; exact hnot ⟨hzb, hzB⟩
        · rintro rfl; exact ⟨hbB, fun h => h.1 rfl⟩
      rw [h1, Finset.union_singleton]; exact hacyc
  have cross2AB : ∀ k, 4 ≤ A.card → 2 ^ k ≤ ((B.card - 3 * d + 1) / 2 + 2) / 3 →
      na = A.card - 2 → nb = B.card - (k + 1) →
      ∃ A' B' : Finset (Fin n), A' ⊆ A ∧ B' ⊆ B ∧ A'.card = na ∧ B'.card = nb ∧
        Acyclic D ((A \ A') ∪ (B \ B')) := by
    intro k hA4 hk hna hnb
    obtain ⟨S, T, hSA, hScard, hTB, hTcard, hacyc⟩ :=
      exists_cross_two hdisj hAori hBori hsemi hdigA hA4 hk
    refine ⟨A \ S, B \ T, Finset.sdiff_subset, Finset.sdiff_subset, ?_, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset hSA, hScard, hna]
    · rw [Finset.card_sdiff_of_subset hTB, hTcard, hnb]
    · rw [Finset.sdiff_sdiff_eq_self hSA, Finset.sdiff_sdiff_eq_self hTB]; exact hacyc
  have cross2BA : ∀ k, 4 ≤ B.card → 2 ^ k ≤ ((A.card - 3 * d + 1) / 2 + 2) / 3 →
      na = A.card - (k + 1) → nb = B.card - 2 →
      ∃ A' B' : Finset (Fin n), A' ⊆ A ∧ B' ⊆ B ∧ A'.card = na ∧ B'.card = nb ∧
        Acyclic D ((A \ A') ∪ (B \ B')) := by
    intro k hB4 hk hna hnb
    obtain ⟨S, T, hSB, hScard, hTA, hTcard, hacyc⟩ :=
      exists_cross_two hdisj.symm hBori hAori (by rwa [Finset.union_comm]) hdigB hB4 hk
    refine ⟨A \ T, B \ S, Finset.sdiff_subset, Finset.sdiff_subset, ?_, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset hTA, hTcard, hna]
    · rw [Finset.card_sdiff_of_subset hSB, hScard, hnb]
    · rw [Finset.sdiff_sdiff_eq_self hTA, Finset.sdiff_sdiff_eq_self hSB, Finset.union_comm]; exact hacyc
  unfold validStep at hstep
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstep
  rcases hstep with ((((((((((((((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h
  · exact pullA 2 (by omega) h.1.2 h.2
  · exact pullB 2 (by omega) h.1.2 h.2
  · exact pullA 3 (by omega) h.1.2 h.2
  · exact pullB 3 (by omega) h.1.2 h.2
  · exact pullA 4 (by omega) h.1.2 h.2
  · exact pullB 4 (by omega) h.1.2 h.2
  · exact pullA 5 (by omega) h.1.2 h.2
  · exact pullB 5 (by omega) h.1.2 h.2
  · exact cross1AB 0 h.1.1.1.1 (by omega) h.1.2 h.2
  · exact cross1AB 1 h.1.1.1.1 (by omega) h.1.2 h.2
  · exact cross1AB 2 h.1.1.1.1 (by omega) h.1.2 h.2
  · exact cross1AB 3 h.1.1.1.1 (by omega) h.1.2 h.2
  · exact cross1AB 4 h.1.1.1.1 (by omega) h.1.2 h.2
  · exact cross1BA 0 h.1.1.1.1 (by omega) h.1.2 h.2
  · exact cross1BA 1 h.1.1.1.1 (by omega) h.1.2 h.2
  · exact cross1BA 2 h.1.1.1.1 (by omega) h.1.2 h.2
  · exact cross1BA 3 h.1.1.1.1 (by omega) h.1.2 h.2
  · exact cross1BA 4 h.1.1.1.1 (by omega) h.1.2 h.2
  · exact cross2AB 0 h.1.1.1.1 (by omega) h.1.2 h.2
  · exact cross2AB 1 h.1.1.1.1 (by omega) h.1.2 h.2
  · exact cross2AB 2 h.1.1.1.1 (by omega) h.1.2 h.2
  · exact cross2AB 3 h.1.1.1.1 (by omega) h.1.2 h.2
  · exact cross2BA 0 h.1.1.1.1 (by omega) h.1.2 h.2
  · exact cross2BA 1 h.1.1.1.1 (by omega) h.1.2 h.2
  · exact cross2BA 2 h.1.1.1.1 (by omega) h.1.2 h.2
  · exact cross2BA 3 h.1.1.1.1 (by omega) h.1.2 h.2

/-- Heuristic next move for the finite check `3 ≤ b ≤ 20` (soundness verified by `validStep`). -/
def remThresh (m : ℕ) : ℕ :=
  if m > 34 then m - 34
  else if m > 29 then m - 29
  else if m > 24 then m - 24
  else if m > 19 then m - 19
  else if m > 14 then m - 14
  else if m > 10 then m - 10
  else if m > 6 then m - 6
  else if m > 2 then m - 2
  else m

def moveScore (p : ℕ × ℕ) : ℕ :=
  (gBound p.1 + gBound p.2) * 10000 + (remThresh p.1 + remThresh p.2) * 100 + (p.1 + p.2)

def pickBest (cands : List (ℕ × ℕ)) : ℕ × ℕ :=
  match cands with
  | [] => (0, 0)
  | h :: t => t.foldl (fun best x => if moveScore x < moveScore best then x else best) h

def pickMoveOrd (a b_ d : ℕ) : ℕ × ℕ :=
  if d == 1 && ((a == 14 && b_ == 15) || (a == 11 && b_ == 14)) then (a, b_ - 4)
  else if d == 1 && a == 10 && b_ == 11 then (a - 4, b_)
  else if d == 1 && ((a == 14 && b_ == 20) || (a == 15 && b_ == 19)) then (a, b_ - 5)
  else if d == 1 && a == 6 && b_ == 11 then (a - 2, b_ - 2)
  else if d == 1 && a == 4 && b_ == 9 then (a - 3, b_)
  else
    let c1 := if b_ ≥ 32 then [(a, b_ - 6)] else []
    let c2 := if b_ ≥ 16 then [(a, b_ - 5)] else []
    let c3 :=
      if a ≥ 1 && b_ > d then
        let half := (b_ - d + 1) / 2
        let k := if half ≥ 16 then 5 else if half ≥ 8 then 4 else if half ≥ 4 then 3 else if half ≥ 2 then 2 else 1
        [(a - 1, b_ - k)]
      else []
    let c4 :=
      if b_ ≥ 1 && a > d then
        let half := (a - d + 1) / 2
        let k := if half ≥ 16 then 5 else if half ≥ 8 then 4 else if half ≥ 4 then 3 else if half ≥ 2 then 2 else 1
        [(a - k, b_ - 1)]
      else []
    let c5 :=
      if a ≥ 4 && b_ > 3 * d then
        let good := ((b_ - 3 * d + 1) / 2 + 2) / 3
        let k := if good ≥ 8 then 4 else if good ≥ 4 then 3 else if good ≥ 2 then 2 else 1
        [(a - 2, b_ - k)]
      else []
    let c6 :=
      if b_ ≥ 4 && a > 3 * d then
        let good := ((a - 3 * d + 1) / 2 + 2) / 3
        let k := if good ≥ 8 then 4 else if good ≥ 4 then 3 else if good ≥ 2 then 2 else 1
        [(a - k, b_ - 2)]
      else []
    pickBest (c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6)

def pickMove (a b_ d : ℕ) : ℕ × ℕ :=
  if a ≤ b_ then pickMoveOrd a b_ d
  else
    let p := pickMoveOrd b_ a d
    (p.2, p.1)

def okH2 : ℕ → ℕ → ℕ → ℕ → Bool
  | b, a, b_, d =>
    if gBound a + gBound b_ ≤ b then true
    else match b with
      | 0 => false
      | b' + 1 =>
        let p := pickMove a b_ d
        validStep a b_ d p.1 p.2 && okH2 b' p.1 p.2 d

open Classical in
lemma okH2_sound {n : ℕ} {D : Fin n → Fin n → Prop} :
    ∀ b (A B : Finset (Fin n)) (d : ℕ),
      Disjoint A B → IsOrient D A → IsOrient D B → IsSemi D (A ∪ B) →
      (∀ a ∈ A, (B.filter (fun w => D a w ∧ D w a)).card ≤ d) →
      (∀ x ∈ B, (A.filter (fun w => D x w ∧ D w x)).card ≤ d) →
      okH2 b A.card B.card d = true → Colorable D (A ∪ B) b := by
  intro b
  induction b with
  | zero =>
    intro A B d _ hAori hBori _ _ _ hok
    unfold okH2 at hok
    by_cases hle : gBound A.card + gBound B.card ≤ 0
    · exact colorable_mono Finset.Subset.rfl hle
        (colorable_union (orient_colorable_gBound A.card A hAori rfl)
          (orient_colorable_gBound B.card B hBori rfl))
    · simp [hle] at hok
  | succ b' ih =>
    intro A B d hdisj hAori hBori hsemi hdigA hdigB hok
    unfold okH2 at hok
    by_cases hle : gBound A.card + gBound B.card ≤ b' + 1
    · exact colorable_mono Finset.Subset.rfl hle
        (colorable_union (orient_colorable_gBound A.card A hAori rfl)
          (orient_colorable_gBound B.card B hBori rfl))
    · simp only [hle, ↓reduceIte, Bool.and_eq_true] at hok
      obtain ⟨hstep, hrec⟩ := hok
      obtain ⟨A', B', hA'A, hB'B, hA'c, hB'c, hacyc⟩ :=
        validStep_sound hdisj hAori hBori hsemi hdigA hdigB hstep
      have hdisj' : Disjoint A' B' := Disjoint.mono hA'A hB'B hdisj
      have hsubU : A' ∪ B' ⊆ A ∪ B := Finset.union_subset_union hA'A hB'B
      have hdigA' : ∀ a ∈ A', (B'.filter (fun w => D a w ∧ D w a)).card ≤ d := fun a ha =>
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hB'B)) (hdigA a (hA'A ha))
      have hdigB' : ∀ x ∈ B', (A'.filter (fun w => D x w ∧ D w x)).card ≤ d := fun x hx =>
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hA'A)) (hdigB x (hB'B hx))
      have hcol' : Colorable D (A' ∪ B') b' :=
        ih A' B' d hdisj' (isOrient_subset hA'A hAori) (isOrient_subset hB'B hBori)
          (isSemi_subset hsubU hsemi) hdigA' hdigB' (by rw [hA'c, hB'c]; exact hrec)
      have hcov : A ∪ B ⊆ (A' ∪ B') ∪ ((A \ A') ∪ (B \ B')) := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxA | hxB
        · by_cases h' : x ∈ A'
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ h')
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxA, h'⟩))
        · by_cases h' : x ∈ B'
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h')
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxB, h'⟩))
      exact colorable_mono hcov le_rfl (colorable_union hcol' (colorable_one_of_acyclic hacyc))

/-- Check `okH2` for all valid `(a, b_)` at a fixed `b` with `1 ≤ a ≤ b_` and `a + b_ ≤ Umax`. -/
def checkB (b : ℕ) : Bool :=
  let umax := 5 * b - 12 + 9 / b
  (List.range (umax / 2)).all fun a0 =>
    let a := a0 + 1
    (List.range (umax + 1 - 2 * a)).all fun δ =>
      let b_ := a + δ
      okH2 b a b_ (umax - (a + b_ - 1))

lemma checkB_all : (List.range 18).all (fun i => checkB (i + 3)) = true := by
  decide

lemma okH2_of_small {b a b_ : ℕ} (hb3 : 3 ≤ b) (hb20 : b ≤ 20)
    (ha : 1 ≤ a) (_ : 1 ≤ b_) (hle : a ≤ b_)
    (hsum : a + b_ ≤ 5 * b - 12 + 9 / b) :
    okH2 b a b_ ((5 * b - 12 + 9 / b) - (a + b_ - 1)) = true := by
  have h1 := List.all_eq_true.mp checkB_all (b - 3) (List.mem_range.mpr (by omega))
  have hb_eq : b - 3 + 3 = b := by omega
  rw [hb_eq] at h1
  unfold checkB at h1
  have h2 := List.all_eq_true.mp h1 (a - 1) (List.mem_range.mpr (by omega))
  have ha_eq : a - 1 + 1 = a := by omega
  simp only [ha_eq] at h2
  have h3 := List.all_eq_true.mp h2 (b_ - a) (List.mem_range.mpr (by omega))
  have hb_eq2 : a + (b_ - a) = b_ := by omega
  simpa [hb_eq2] using h3

open Classical in
/-- Main theorem `OMA.R_arxiv_2407_05827_R1.H2`. -/
theorem arxiv_2407_05827_h2 :
    ∀ (n b : ℕ) (D : Fin n → Fin n → Prop) (U : Finset (Fin n)), 3 ≤ b →
      (∀ v, ¬ D v v) →
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → D x y ∨ D y x) →
      (∃ part : Fin n → Bool, ∀ x ∈ U, ∀ y ∈ U, D x y → D y x → part x ≠ part y) →
      (∃ x ∈ U, ∃ y ∈ U, D x y ∧ D y x) →
      (∀ v ∈ U, (b : ℝ) * (((U.filter (D v)).card : ℝ) + ((U.filter fun w => D w v).card : ℝ))
        ≤ (b : ℝ)^2 + (2*(b : ℝ)-3)^2) → (∃ (c : Fin n → Fin b) (r : Fin n → ℤ),
        ∀ i ∈ U, ∀ j ∈ U, D i j → c i = c j → r i < r j) := by
  classical
  intro n b D U hb hloop hsemi ⟨part, hpart⟩ ⟨x0, hx0, y0, hy0, hxy0, hyx0⟩ hdeg
  apply colorable_to_ranked (by omega : 0 < b)
  let A := U.filter (fun v => part v = false)
  let B := U.filter (fun v => part v = true)
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2
  have hAB : A ∪ B = U := by
    ext v; simp only [Finset.mem_union, Finset.mem_filter, A, B]
    cases part v <;> simp
  have hAori : IsOrient D A := fun u hu v hv ⟨huv, hvu⟩ => by
    have h1 := (Finset.mem_filter.mp hu).2
    have h2 := (Finset.mem_filter.mp hv).2
    exact hpart u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv hvu (h1.trans h2.symm)
  have hBori : IsOrient D B := fun u hu v hv ⟨huv, hvu⟩ => by
    have h1 := (Finset.mem_filter.mp hu).2
    have h2 := (Finset.mem_filter.mp hv).2
    exact hpart u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv hvu (h1.trans h2.symm)
  have hAne : 1 ≤ A.card := by
    have hne := hpart x0 hx0 y0 hy0 hxy0 hyx0
    cases hx : part x0
    · exact Finset.card_pos.mpr ⟨x0, Finset.mem_filter.mpr ⟨hx0, hx⟩⟩
    · have hy : part y0 = false := by cases hy' : part y0 <;> simp_all
      exact Finset.card_pos.mpr ⟨y0, Finset.mem_filter.mpr ⟨hy0, hy⟩⟩
  have hBne : 1 ≤ B.card := by
    have hne := hpart x0 hx0 y0 hy0 hxy0 hyx0
    cases hx : part x0
    · have hy : part y0 = true := by cases hy' : part y0 <;> simp_all
      exact Finset.card_pos.mpr ⟨y0, Finset.mem_filter.mpr ⟨hy0, hy⟩⟩
    · exact Finset.card_pos.mpr ⟨x0, Finset.mem_filter.mpr ⟨hx0, hx⟩⟩
  -- Translate real degree bound into ℕ bound: ∀ v ∈ U, (U.card - 1) + digDeg v ≤ 5*b - 12 + 9/b
  let umax : ℕ := 5 * b - 12 + 9 / b
  have hdig_bound : ∀ v ∈ U, (U.card - 1) + (U.filter (fun w => D v w ∧ D w v)).card ≤ umax := by
    intro v hv
    let Out := U.filter (D v)
    let In := U.filter (fun w => D w v)
    have hunion : Out ∪ In = U.erase v := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Out, In]
      constructor
      · rintro (⟨hw, hvw⟩ | ⟨hw, hwv⟩)
        · exact ⟨fun heq => hloop v (heq ▸ hvw), hw⟩
        · exact ⟨fun heq => hloop v (heq ▸ hwv), hw⟩
      · rintro ⟨hwv, hw⟩
        rcases hsemi v hv w hw hwv.symm with h | h
        · exact Or.inl ⟨hw, h⟩
        · exact Or.inr ⟨hw, h⟩
    have hinter : Out ∩ In = U.filter (fun w => D v w ∧ D w v) := by
      ext w; simp only [Finset.mem_inter, Finset.mem_filter, Out, In]; tauto
    have hsum_card : Out.card + In.card = (U.card - 1) + (U.filter (fun w => D v w ∧ D w v)).card := by
      have h := Finset.card_union_add_card_inter Out In
      rw [hunion, hinter, Finset.card_erase_of_mem hv] at h
      exact h.symm
    have hreal : (b : ℝ) * ((Out.card : ℝ) + (In.card : ℝ)) ≤ (b : ℝ)^2 + (2*(b : ℝ)-3)^2 := hdeg v hv
    have hnat_mul : b * (Out.card + In.card) ≤ 5 * b ^ 2 - 12 * b + 9 := by
      have h1 : ((b * (Out.card + In.card) : ℕ) : ℝ) ≤ ((5 * b ^ 2 - 12 * b + 9 : ℕ) : ℝ) := by
        have hsub : 12 * b ≤ 5 * b ^ 2 := by nlinarith
        rw [Nat.cast_add, Nat.cast_sub hsub]
        push_cast
        nlinarith
      exact_mod_cast h1
    have hdiv : Out.card + In.card ≤ umax := by
      have h1 : b * (Out.card + In.card) ≤ b * (5 * b - 12) + 9 := by
        have : b * (5 * b - 12) + 9 = 5 * b ^ 2 - 12 * b + 9 := by
          have : 12 ≤ 5 * b := by omega
          zify [this, show 12 * b ≤ 5 * b ^ 2 by nlinarith]; ring
        omega
      have h2 : Out.card + In.card ≤ (b * (5 * b - 12) + 9) / b :=
        Nat.le_div_iff_mul_le (by omega : 0 < b) |>.mpr (by rw [mul_comm]; exact h1)
      have h3 : (b * (5 * b - 12) + 9) / b = 5 * b - 12 + 9 / b := by
        rw [Nat.mul_add_div (by omega : 0 < b)]
      omega
    omega
  have hU_le : U.card ≤ umax := by
    have h1 := hdig_bound x0 hx0
    have h2 : 1 ≤ (U.filter (fun w => D x0 w ∧ D w x0)).card :=
      Finset.card_pos.mpr ⟨y0, Finset.mem_filter.mpr ⟨hy0, hxy0, hyx0⟩⟩
    omega
  have hcard_AB : A.card + B.card = U.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hAB]
  rw [← hAB]
  by_cases hb21 : 21 ≤ b
  · have h9 : 9 / b = 0 := Nat.div_eq_of_lt (by omega)
    have hgA := six_mul_gBound_le A.card
    have hgB := six_mul_gBound_le B.card
    have hle : gBound A.card + gBound B.card ≤ b := by
      dsimp [umax] at hU_le
      omega
    exact colorable_mono Finset.Subset.rfl hle
      (colorable_union (orient_colorable_gBound A.card A hAori rfl)
        (orient_colorable_gBound B.card B hBori rfl))
  · have hb20 : b ≤ 20 := by omega
    let d : ℕ := umax - (U.card - 1)
    have hdigA : ∀ a ∈ A, (B.filter (fun w => D a w ∧ D w a)).card ≤ d := fun a ha => by
      have haU : a ∈ U := Finset.mem_filter.mp ha |>.1
      have hsub : B.filter (fun w => D a w ∧ D w a) ⊆ U.filter (fun w => D a w ∧ D w a) :=
        Finset.filter_subset_filter _ (Finset.filter_subset _ _)
      have h1 := Finset.card_le_card hsub
      have h2 := hdig_bound a haU
      omega
    have hdigB : ∀ x ∈ B, (A.filter (fun w => D x w ∧ D w x)).card ≤ d := fun x hx => by
      have hxU : x ∈ U := Finset.mem_filter.mp hx |>.1
      have hsub : A.filter (fun w => D x w ∧ D w x) ⊆ U.filter (fun w => D x w ∧ D w x) :=
        Finset.filter_subset_filter _ (Finset.filter_subset _ _)
      have h1 := Finset.card_le_card hsub
      have h2 := hdig_bound x hxU
      omega
    have hsemi' : IsSemi D (A ∪ B) := by rwa [hAB]
    by_cases hABle : A.card ≤ B.card
    · have hok : okH2 b A.card B.card d = true := by
        simpa [d, umax, hcard_AB] using okH2_of_small hb hb20 hAne hBne hABle (by omega)
      exact okH2_sound b A B d hdisj hAori hBori hsemi' hdigA hdigB hok
    · have hBAle : B.card ≤ A.card := by omega
      have hok : okH2 b B.card A.card d = true := by
        simpa [d, umax, add_comm, hcard_AB] using okH2_of_small hb hb20 hBne hAne hBAle (by omega)
      rw [Finset.union_comm]
      exact okH2_sound b B A d hdisj.symm hBori hAori (by rwa [Finset.union_comm]) hdigB hdigA hok

end Arxiv240705827H2

theorem OMA.solution : OMA.R_arxiv_2407_05827_R1.H2 :=
  Arxiv240705827H2.arxiv_2407_05827_h2
