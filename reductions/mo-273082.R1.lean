import OMAStatements.S_mo_273082
import Mathlib

/-!
The whole subvariety interval is determined by single-law extensions. An
obstruction to finite generation is a fixed-rank list of inequivalent words
longer than the restricted Burnside bound. Conversely, with a finite interval,
if all the relatively free groups of finite rank were finite, one of them
would already generate the variety.

For the restricted Burnside bound, see M. Vaughan-Lee and E. Zelmanov,
Bounds in the Restricted Burnside Problem, J. Austral. Math. Soc. A 67 (1999),
261–271, https://doi.org/10.1017/S144678870000121X.
-/

namespace OMA.R_mo_273082_R1

open OMA.S_mo_273082

private abbrev F := FreeGroup ℕ

private theorem mem_laws {G : Type} [Group G] {w : F} :
    w ∈ laws G ↔ ∀ φ : F →* G, φ w = 1 := by
  simp [laws, MonoidHom.mem_ker]

private theorem fully_laws (G : Type) [Group G] : FullyInvariant (laws G) := by
  intro φ _ hx
  obtain ⟨w, hw, rfl⟩ := hx
  exact mem_laws.mpr (fun ψ => mem_laws.mp hw (ψ.comp φ))

private theorem fully_lawsFrom (S : Set F) : FullyInvariant (lawsFrom S) := by
  intro φ _ hx
  obtain ⟨w, hw, rfl⟩ := hx
  change w ∈ lawsFrom S at hw
  rw [lawsFrom, Subgroup.mem_sInf] at hw ⊢
  exact fun M hM => hM.1 φ ⟨w, hw M hM, rfl⟩

private theorem subset_lawsFrom (S : Set F) : S ⊆ lawsFrom S := by
  intro w hw
  exact Subgroup.mem_sInf.mpr (fun _ hM => hM.2 hw)

private def principal (L : Subgroup F) (w : F) : Subgroup F := lawsFrom (insert w (L : Set F))

private theorem principal_ge (L : Subgroup F) (w : F) : L ≤ principal L w :=
  fun _ hw => subset_lawsFrom _ (Set.mem_insert_of_mem w hw)

private theorem mem_principal (L : Subgroup F) (w : F) : w ∈ principal L w :=
  subset_lawsFrom _ (Set.mem_insert w _)

private theorem principal_le {L M : Subgroup F} {w : F}
    (hM : FullyInvariant M) (hLM : L ≤ M) (hw : w ∈ M) : principal L w ≤ M :=
  sInf_le ⟨hM, Set.insert_subset_iff.mpr ⟨hw, hLM⟩⟩

private theorem finite_interval_iff (L : Subgroup F) :
    {M : Subgroup F | FullyInvariant M ∧ L ≤ M}.Finite ↔ (Set.range (principal L)).Finite := by
  constructor
  · intro h
    exact h.subset (by rintro _ ⟨w, rfl⟩; exact ⟨fully_lawsFrom _, principal_ge L w⟩)
  · intro h
    refine (h.powerset.image sSup).subset ?_
    intro M hM
    refine ⟨principal L '' (M : Set F), Set.image_subset_range _ _, ?_⟩
    apply le_antisymm
    · apply sSup_le
      rintro _ ⟨w, hw, rfl⟩
      exact principal_le hM.1 hM.2 hw
    · intro w hw
      exact le_sSup (s := principal L '' (M : Set F)) ⟨w, hw, rfl⟩ (mem_principal L w)

private theorem normal_of_fully {L : Subgroup F} (hL : FullyInvariant L) : L.Normal := by
  constructor
  intro w hw g
  exact hL (MulAut.conj g).toMonoidHom ⟨w, hw, rfl⟩

private def embed (k : ℕ) : FreeGroup (Fin k) →* F := FreeGroup.map Fin.val

private def rankKernel (L : Subgroup F) (k : ℕ) : Subgroup (FreeGroup (Fin k)) := L.comap (embed k)

private instance rankNormal (L : Subgroup F) [L.Normal] (k : ℕ) : (rankKernel L k).Normal :=
  inferInstanceAs (L.comap (embed k)).Normal

private abbrev Rank (L : Subgroup F) [L.Normal] (k : ℕ) := FreeGroup (Fin k) ⧸ rankKernel L k

private def rankMk (L : Subgroup F) [L.Normal] (k : ℕ) : FreeGroup (Fin k) →* Rank L k :=
  QuotientGroup.mk' (rankKernel L k)

private theorem rankMk_surj (L : Subgroup F) [L.Normal] (k : ℕ) :
    Function.Surjective (rankMk L k) := QuotientGroup.mk'_surjective _

private theorem rankMk_eq_one {L : Subgroup F} [L.Normal] {k : ℕ} (w : FreeGroup (Fin k)) :
    rankMk L k w = 1 ↔ embed k w ∈ L := QuotientGroup.eq_one_iff w

private theorem rankMk_eq_iff {L : Subgroup F} [L.Normal] {k : ℕ} (u v : FreeGroup (Fin k)) :
    rankMk L k u = rankMk L k v ↔ (embed k u)⁻¹ * embed k v ∈ L := by
  simpa only [map_mul, map_inv, inv_mul_eq_one] using (rankMk_eq_one (L := L) (u⁻¹ * v))

private theorem laws_rank {L : Subgroup F} [L.Normal] (hL : FullyInvariant L) (k : ℕ) :
    L ≤ laws (Rank L k) := by
  intro w hw
  apply mem_laws.mpr
  intro φ
  choose v hv using fun i : ℕ => rankMk_surj L k (φ (FreeGroup.of i))
  let ψ : F →* FreeGroup (Fin k) := FreeGroup.lift v
  have hψ : (rankMk L k).comp ψ = φ := by
    apply FreeGroup.ext_hom
    intro i
    simpa [ψ] using hv i
  have hmem : embed k (ψ w) ∈ L := hL ((embed k).comp ψ) ⟨w, hw, rfl⟩
  have hx := (rankMk_eq_one (L := L) (ψ w)).mpr hmem
  simpa [← hψ] using hx

private theorem laws_le_of_injective {G K : Type} [Group G] [Group K] (φ : G →* K)
    (hφ : Function.Injective φ) : laws K ≤ laws G := by
  intro w hw
  exact mem_laws.mpr fun ψ => hφ (by simpa using mem_laws.mp hw (φ.comp ψ))

private theorem embed_comp_castLE {k l : ℕ} (h : k ≤ l) :
    (embed l).comp (FreeGroup.map (Fin.castLE h)) = embed k := by
  apply FreeGroup.ext_hom
  intro i
  simp [embed]

private theorem laws_rank_antitone (L : Subgroup F) [L.Normal] :
    Antitone (fun k => laws (Rank L k)) := by
  intro k l hkl
  let φ := FreeGroup.map (Fin.castLE hkl)
  have he (w : FreeGroup (Fin k)) : embed l (φ w) = embed k w :=
    DFunLike.congr_fun (embed_comp_castLE hkl) w
  have hk : rankKernel L k ≤ ((rankMk L l).comp φ).ker := by
    intro w hw
    exact (rankMk_eq_one (L := L) (φ w)).mpr (he w ▸ hw)
  let ψ : Rank L k →* Rank L l := QuotientGroup.lift _ ((rankMk L l).comp φ) hk
  apply laws_le_of_injective ψ
  intro a b hab
  obtain ⟨u, rfl⟩ := rankMk_surj L k a
  obtain ⟨v, rfl⟩ := rankMk_surj L k b
  change rankMk L l (φ u) = rankMk L l (φ v) at hab
  exact (rankMk_eq_iff u v).mpr (by simpa only [he] using (rankMk_eq_iff (φ u) (φ v)).mp hab)

private theorem exists_rank_word (w : F) : ∃ k, ∃ u : FreeGroup (Fin k), embed k u = w := by
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨0, 1, map_one _⟩
  | of x => exact ⟨x + 1, FreeGroup.of ⟨x, Nat.lt_succ_self x⟩, by simp [embed]⟩
  | inv_of x => exact ⟨x + 1, (FreeGroup.of ⟨x, Nat.lt_succ_self x⟩)⁻¹, by simp [embed]⟩
  | mul x y ihx ihy =>
    obtain ⟨k, u, rfl⟩ := ihx
    obtain ⟨l, v, rfl⟩ := ihy
    exact ⟨max k l, FreeGroup.map (Fin.castLE (le_max_left k l)) u *
      FreeGroup.map (Fin.castLE (le_max_right k l)) v, by
        rw [map_mul, ← MonoidHom.comp_apply, embed_comp_castLE,
          ← MonoidHom.comp_apply, embed_comp_castLE]⟩

private def retractWord (k : ℕ) (i : ℕ) : FreeGroup (Fin k) :=
  if h : i < k then FreeGroup.of ⟨i, h⟩ else 1

private theorem retract_embed (k : ℕ) :
    (FreeGroup.lift (retractWord k)).comp (embed k) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro i
  simp [embed, retractWord, i.isLt]

private theorem exists_rank_nonlaw {L : Subgroup F} [L.Normal] {w : F} (hw : w ∉ L) :
    ∃ k, w ∉ laws (Rank L k) := by
  obtain ⟨k, u, rfl⟩ := exists_rank_word w
  refine ⟨k, fun hm => hw ((rankMk_eq_one (L := L) u).mp ?_)⟩
  have h := mem_laws.mp hm ((rankMk L k).comp (FreeGroup.lift (retractWord k)))
  change rankMk L k (((FreeGroup.lift (retractWord k)).comp (embed k)) u) = 1 at h
  simpa only [retract_embed, MonoidHom.id_apply] using h

private theorem some_rank_realizes {L : Subgroup F} [L.Normal] (hL : FullyInvariant L)
    (hf : {M : Subgroup F | FullyInvariant M ∧ L ≤ M}.Finite) :
    ∃ k, laws (Rank L k) = L := by
  let A : Set (Subgroup F) := Set.range (fun k => laws (Rank L k))
  have hA : A.Finite := hf.subset (by rintro _ ⟨k, rfl⟩; exact ⟨fully_laws _, laws_rank hL k⟩)
  obtain ⟨M, hM⟩ := hA.isPWO.exists_minimal ⟨_, ⟨0, rfl⟩⟩
  obtain ⟨k, rfl⟩ := hM.1
  refine ⟨k, le_antisymm (fun w hw => ?_) (laws_rank hL k)⟩
  by_contra hwl
  obtain ⟨l, hl⟩ := exists_rank_nonlaw hwl
  have hkmax := laws_rank_antitone L (le_max_left k l)
  have hmin := hM.2 (show laws (Rank L (max k l)) ∈ A from ⟨_, rfl⟩) hkmax
  exact hl (laws_rank_antitone L (le_max_right k l) (hmin hw))

private theorem rank_finite_of_laws {L : Subgroup F} [L.Normal] {G : Type} [Group G] [Finite G]
    (hG : L = laws G) (k : ℕ) : Finite (Rank L k) := by
  let φ : FreeGroup (Fin k) →* ((Fin k → G) → G) := MonoidHom.pi (fun v => FreeGroup.lift v)
  have hk : rankKernel L k ≤ φ.ker := by
    intro w hw
    have hmem : embed k w ∈ laws G := hG ▸ hw
    change φ w = 1
    funext v
    let f : ℕ → G := fun i => if h : i < k then v ⟨i, h⟩ else 1
    have he : (FreeGroup.lift f).comp (embed k) = FreeGroup.lift v := by
      apply FreeGroup.ext_hom
      intro i
      simp [embed, f, i.isLt]
    change FreeGroup.lift v w = 1
    rw [← he]
    exact mem_laws.mp hmem (FreeGroup.lift f)
  let ψ : Rank L k →* ((Fin k → G) → G) := QuotientGroup.lift _ φ hk
  refine Finite.of_injective ψ ?_
  intro a b hab
  obtain ⟨u, rfl⟩ := rankMk_surj L k a
  obtain ⟨v, rfl⟩ := rankMk_surj L k b
  change φ u = φ v at hab
  apply (rankMk_eq_iff u v).mpr
  rw [hG]
  apply mem_laws.mpr
  intro χ
  let f : Fin k → G := fun i => χ (FreeGroup.of i.val)
  have he : χ.comp (embed k) = FreeGroup.lift f := by
    apply FreeGroup.ext_hom
    intro i
    simp [embed, f]
  have huv := congrFun hab f
  have e : χ (embed k u) = χ (embed k v) := by
    change FreeGroup.lift f u = FreeGroup.lift f v at huv
    rw [← he] at huv
    exact huv
  simp [e]

private def IsBound (n k b : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [Finite G], (∀ g : G, g ^ n = 1) →
    (∃ φ : FreeGroup (Fin k) →* G, Function.Surjective φ) → Nat.card G ≤ b

/-- The restricted Burnside theorem in the order-bound formulation. -/
def H1 : Prop := ∀ n k : ℕ, 1 ≤ n → ∃ b, IsBound n k b

private def TooManyWords (L : Subgroup F) (k b : ℕ) : Prop :=
  ∃ w : Fin (b + 1) → FreeGroup (Fin k), ∀ i j, i ≠ j → (embed k (w i))⁻¹ * embed k (w j) ∉ L

/-- A finite basis with finitely many single-law closures and a fixed-rank
word certificate exceeding any supplied restricted Burnside bound. -/
def H2 : Prop :=
  ∃ (S : Set F) (n k : ℕ), S.Finite ∧ 1 ≤ n ∧ (FreeGroup.of 0 : F) ^ n ∈ S ∧
    (Set.range (principal (lawsFrom S))).Finite ∧
    ∀ b, IsBound n k b → TooManyWords (lawsFrom S) k b

private theorem tooManyWords_of_infinite {L : Subgroup F} [L.Normal] {k : ℕ}
    [Infinite (Rank L k)] (b : ℕ) : TooManyWords L k b := by
  let j : ℕ ↪ Rank L k := Infinite.natEmbedding _
  choose w hw using fun i : Fin (b + 1) => rankMk_surj L k (j i.val)
  exact ⟨w, fun i l hne hl => hne (Fin.ext (j.injective (by
    simpa only [hw] using (rankMk_eq_iff (w i) (w l)).mpr hl)))⟩

private theorem rank_le_of_bound {L : Subgroup F} [L.Normal] (hL : FullyInvariant L) {n k b : ℕ}
    [Finite (Rank L k)] (hn : (FreeGroup.of 0 : F) ^ n ∈ L) (hb : IsBound n k b) :
    Nat.card (Rank L k) ≤ b := by
  refine hb _ (fun g => ?_) ⟨rankMk L k, rankMk_surj L k⟩
  have h := mem_laws.mp (laws_rank hL k hn) (FreeGroup.lift (fun _ : ℕ => g))
  simpa using h

theorem main : H1 → H2 → type_of% @OMA.S_mo_273082.main := by
  intro hburn ⟨S, n, k, hS, hn, hpow, hprincipal, hcert⟩
  let L := lawsFrom S
  have hL : FullyInvariant L := fully_lawsFrom S
  let : L.Normal := normal_of_fully hL
  refine ⟨L, hL, ⟨n, hn, subset_lawsFrom S hpow⟩, ⟨S, hS, rfl⟩,
    (finite_interval_iff L).mpr hprincipal, ?_⟩
  intro G _ _ hG
  let : Finite (Rank L k) := rank_finite_of_laws hG k
  obtain ⟨b, hb⟩ := hburn n k hn
  obtain ⟨w, hw⟩ := hcert b hb
  have hinj : Function.Injective (fun i => rankMk L k (w i)) := by
    intro i j hij
    by_contra hne
    exact hw i j hne ((rankMk_eq_iff (w i) (w j)).mp hij)
  have hcard := Nat.card_le_card_of_injective _ hinj
  have hr := rank_le_of_bound hL (subset_lawsFrom S hpow) hb
  rw [Nat.card_fin] at hcard
  omega

/-- Every original witness gives a finite basis with the same fixed rank
working for all restricted Burnside bounds. -/
private theorem witnesses_of_main (h : type_of% @OMA.S_mo_273082.main) : H2 := by
  obtain ⟨L, hL, ⟨n, hn, hp⟩, ⟨S, hS, he⟩, hf, hno⟩ := h
  let : L.Normal := normal_of_fully hL
  obtain ⟨k, hk⟩ := some_rank_realizes hL hf
  have : Infinite (Rank L k) := by
    apply not_finite_iff_infinite.mp
    intro hfin
    exact hno (Rank L k) hk.symm
  let T := insert ((FreeGroup.of 0 : F) ^ n) S
  have hTL : lawsFrom T = L := by
    apply le_antisymm
    · exact sInf_le ⟨hL, Set.insert_subset_iff.mpr ⟨hp, he ▸ subset_lawsFrom S⟩⟩
    · rw [he]
      exact sInf_le ⟨fully_lawsFrom T, (Set.subset_insert _ _).trans (subset_lawsFrom T)⟩
  refine ⟨T, n, k, hS.insert _, hn, Set.mem_insert _ _, ?_, ?_⟩
  · rw [hTL]
    exact (finite_interval_iff L).mp hf
  · intro b _
    rw [hTL]
    exact tooManyWords_of_infinite b

private theorem certificate_iff (hburn : H1) : H2 ↔ type_of% @OMA.S_mo_273082.main :=
  ⟨main hburn, witnesses_of_main⟩

end OMA.R_mo_273082_R1
