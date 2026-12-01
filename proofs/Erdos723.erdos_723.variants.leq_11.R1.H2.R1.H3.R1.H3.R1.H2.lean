import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H3_R1_H3_R1
import Mathlib

namespace OMA_Erdos723

-- ============================================================
-- 1. Exact Target Definitions & Cover6 + S_6 Invariance
-- ============================================================

def isPerfectMatching (L : Finset (Fin 111)) (M : Finset (Finset (Fin 111))) : Prop :=
  M.card = 3 ∧ (∀ e ∈ M, e ⊆ L ∧ e.card = 2) ∧
    ∀ l ∈ L, ∃! e, e ∈ M ∧ l ∈ e

def isExteriorLabel (L : Finset (Fin 111)) (C : Finset (Finset (Finset (Fin 111)))) : Prop :=
  C.card = 2 ∧ (∀ M ∈ C, isPerfectMatching L M) ∧
    ∀ M ∈ C, ∀ N ∈ C, M ≠ N → Disjoint M N

def HasStarCover : Prop :=
  ∃ L : Finset (Fin 111), L.card = 6 ∧
    ∃ stars : ↥(L.powersetCard 2) → Fin 6 → Finset (Finset (Finset (Finset (Fin 111)))),
      (∀ e i C, C ∈ stars e i → isExteriorLabel L C ∧ ∀ M ∈ C, e.val ∉ M) ∧
      (∀ e i M, isPerfectMatching L M → e.val ∉ M → ∃! C, C ∈ stars e i ∧ M ∈ C) ∧
      (∀ e C, isExteriorLabel L C → (∀ M ∈ C, e.val ∉ M) → ∃! i, C ∈ stars e i) ∧
      ∀ e f, e ≠ f → ∀ i j, (stars e i ∩ stars f j).card ≤ 1

def isPM6 (M : Finset (Finset (Fin 6))) : Prop :=
  M.card = 3 ∧ (∀ e ∈ M, e.card = 2) ∧ ∀ l : Fin 6, ∃! e, e ∈ M ∧ l ∈ e

def isEL6 (C : Finset (Finset (Finset (Fin 6)))) : Prop :=
  C.card = 2 ∧ (∀ M ∈ C, isPM6 M) ∧ ∀ M ∈ C, ∀ N ∈ C, M ≠ N → Disjoint M N

abbrev E6 := ↥((Finset.univ : Finset (Fin 6)).powersetCard 2)

structure Cover6 where
  stars : E6 → Fin 6 → Finset (Finset (Finset (Finset (Fin 6))))
  mem_ok : ∀ e i C, C ∈ stars e i → isEL6 C ∧ ∀ M ∈ C, e.val ∉ M
  match_u : ∀ e i M, isPM6 M → e.val ∉ M → ∃! C, C ∈ stars e i ∧ M ∈ C
  part_u : ∀ e C, isEL6 C → (∀ M ∈ C, e.val ∉ M) → ∃! i, C ∈ stars e i
  inter_le : ∀ e f, e ≠ f → ∀ i j, (stars e i ∩ stars f j).card ≤ 1

def mapEmb {α β : Type} (ι : α ↪ β) : Finset α ↪ Finset β where
  toFun s := s.map ι
  inj' s t h := by
    ext x
    have := Finset.ext_iff.mp h (ι x)
    simpa using this

lemma disjoint_map_iff {α β : Type} (f : α ↪ β) (s t : Finset α) :
    Disjoint (s.map f) (t.map f) ↔ Disjoint s t := by
  simp only [Finset.disjoint_left, Finset.mem_map]
  constructor
  · intro h x hx hxt; exact h ⟨x, hx, rfl⟩ ⟨x, hxt, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩; exact h hx (f.injective hyx ▸ hy)

lemma map_mem_iff_of_subset {α β : Type} [DecidableEq α] [DecidableEq β]
    (ι : α ↪ β) (s : Finset β) (hs : ∀ x ∈ s, x ∈ Set.range ι) :
    ∃ t : Finset α, t.map ι = s := by
  classical
  refine ⟨s.preimage ι (fun a _ b _ h => ι.injective h), ?_⟩
  ext y
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact Finset.mem_preimage.mp hx
  · intro hy; obtain ⟨x, rfl⟩ := hs y hy; exact ⟨x, Finset.mem_preimage.mpr hy, rfl⟩

lemma hasStarCover_to_cover6 (h : HasStarCover) : Nonempty Cover6 := by
  classical
  rcases h with ⟨L, hL, stars, hmem, hmatch, hpart, hinter⟩
  have hcard : Fintype.card (Fin 6) = Fintype.card L := by simp [hL]
  let φ : Fin 6 ≃ L := Fintype.equivOfCardEq hcard
  let ι : Fin 6 ↪ Fin 111 := ⟨fun x => (φ x).val, fun a b hab => φ.injective (Subtype.ext hab)⟩
  have hrange : ∀ y : Fin 111, y ∈ L ↔ y ∈ Set.range ι := fun y => by
    constructor
    · intro hy; refine ⟨φ.symm ⟨y, hy⟩, ?_⟩; change (φ (φ.symm ⟨y, hy⟩)).val = y; simp
    · rintro ⟨x, rfl⟩; exact (φ x).2
  let m1 := mapEmb ι
  let m2 := mapEmb m1
  let m3 := mapEmb m2
  have hm1_sub : ∀ e : Finset (Fin 6), m1 e ⊆ L := fun e y hy => by
    rcases Finset.mem_map.mp hy with ⟨x, _, rfl⟩; exact (φ x).2
  have hm1_pre : ∀ e : Finset (Fin 111), e ⊆ L → ∃ e0 : Finset (Fin 6), m1 e0 = e := fun e he =>
    map_mem_iff_of_subset ι e (fun y hy => (hrange y).mp (he hy))
  have hm2_pm : ∀ M : Finset (Finset (Fin 6)), isPM6 M ↔ isPerfectMatching L (m2 M) := fun M => by
    constructor
    · rintro ⟨hc, he2, hcov⟩
      refine ⟨(Finset.card_map m1).trans hc, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_map.mp he with ⟨e0, he0, rfl⟩
        exact ⟨hm1_sub e0, (Finset.card_map ι).trans (he2 e0 he0)⟩
      · intro l hl
        obtain ⟨x, rfl⟩ := (hrange l).mp hl
        obtain ⟨e0, ⟨he0, hx0⟩, hu⟩ := hcov x
        refine ⟨m1 e0, ⟨Finset.mem_map_of_mem m1 he0, Finset.mem_map_of_mem ι hx0⟩, ?_⟩
        rintro e ⟨he, hl'⟩
        rcases Finset.mem_map.mp he with ⟨e1, he1, rfl⟩
        rcases Finset.mem_map.mp hl' with ⟨x', hx', hx'eq⟩
        have hxx := ι.injective hx'eq; subst hxx
        exact congrArg m1 (hu e1 ⟨he1, hx'⟩)
    · rintro ⟨hc, he2, hcov⟩
      refine ⟨(Finset.card_map m1).symm.trans hc, ?_, ?_⟩
      · intro e0 he0
        exact (Finset.card_map ι).symm.trans (he2 (m1 e0) (Finset.mem_map_of_mem m1 he0)).2
      · intro x
        obtain ⟨e, ⟨he, hx⟩, hu⟩ := hcov (ι x) ((hrange _).mpr ⟨x, rfl⟩)
        rcases Finset.mem_map.mp he with ⟨e0, he0, rfl⟩
        rcases Finset.mem_map.mp hx with ⟨x', hx', hx'eq⟩
        have hxx := ι.injective hx'eq; subst hxx
        refine ⟨e0, ⟨he0, hx'⟩, ?_⟩
        rintro e1 ⟨he1, hx1⟩
        exact m1.injective (hu (m1 e1) ⟨Finset.mem_map_of_mem m1 he1, Finset.mem_map_of_mem ι hx1⟩)
  have hm2_pre : ∀ M, isPerfectMatching L M → ∃ M0, m2 M0 = M := fun M hM =>
    map_mem_iff_of_subset m1 M (fun e he => hm1_pre e (hM.2.1 e he).1)
  have hm3_el : ∀ C, isEL6 C ↔ isExteriorLabel L (m3 C) := fun C => by
    constructor
    · rintro ⟨hc, hpm, hdisj⟩
      refine ⟨(Finset.card_map m2).trans hc, ?_, ?_⟩
      · intro M hM
        rcases Finset.mem_map.mp hM with ⟨M0, hM0, rfl⟩
        exact (hm2_pm M0).mp (hpm M0 hM0)
      · intro M hM N hN hMN
        rcases Finset.mem_map.mp hM with ⟨M0, hM0, rfl⟩
        rcases Finset.mem_map.mp hN with ⟨N0, hN0, rfl⟩
        exact (disjoint_map_iff m1 M0 N0).mpr (hdisj M0 hM0 N0 hN0 (fun h => hMN (congrArg m2 h)))
    · rintro ⟨hc, hpm, hdisj⟩
      refine ⟨(Finset.card_map m2).symm.trans hc, ?_, ?_⟩
      · intro M0 hM0
        exact (hm2_pm M0).mpr (hpm (m2 M0) (Finset.mem_map_of_mem m2 hM0))
      · intro M0 hM0 N0 hN0 hne
        exact (disjoint_map_iff m1 M0 N0).mp
          (hdisj (m2 M0) (Finset.mem_map_of_mem m2 hM0) (m2 N0) (Finset.mem_map_of_mem m2 hN0)
            (fun h => hne (m2.injective h)))
  have hm3_pre : ∀ C, isExteriorLabel L C → ∃ C0, m3 C0 = C := fun C hC =>
    map_mem_iff_of_subset m2 C (fun M hM => hm2_pre M (hC.2.1 M hM))
  let mapE : E6 → ↥(L.powersetCard 2) := fun e =>
    ⟨m1 e.val, Finset.mem_powersetCard.mpr ⟨hm1_sub e.val, (Finset.card_map ι).trans (Finset.mem_powersetCard.mp e.2).2⟩⟩
  let stars6 : E6 → Fin 6 → Finset (Finset (Finset (Finset (Fin 6)))) := fun e i =>
    (stars (mapE e) i).preimage m3 (fun a _ b _ h => m3.injective h)
  refine ⟨⟨stars6, ?_, ?_, ?_, ?_⟩⟩
  · intro e i C hC
    obtain ⟨hel, havoid⟩ := hmem (mapE e) i (m3 C) (Finset.mem_preimage.mp hC)
    exact ⟨(hm3_el C).mpr hel, fun M hM heM =>
      havoid (m2 M) (Finset.mem_map_of_mem m2 hM) (Finset.mem_map_of_mem m1 heM)⟩
  · intro e i M hM havoid
    have hav' : (mapE e).val ∉ m2 M := fun h => by
      rcases Finset.mem_map.mp h with ⟨e', he', heq⟩
      exact havoid (m1.injective heq ▸ he')
    obtain ⟨C, ⟨hCs, hMC⟩, hu⟩ := hmatch (mapE e) i (m2 M) ((hm2_pm M).mp hM) hav'
    obtain ⟨C0, rfl⟩ := hm3_pre C (hmem (mapE e) i C hCs).1
    refine ⟨C0, ⟨Finset.mem_preimage.mpr hCs, (Finset.mem_map' m2).mp hMC⟩, ?_⟩
    rintro C1 ⟨hC1s, hMC1⟩
    exact m3.injective (hu (m3 C1) ⟨Finset.mem_preimage.mp hC1s, Finset.mem_map_of_mem m2 hMC1⟩)
  · intro e C hC havoid
    have hav' : ∀ M ∈ m3 C, (mapE e).val ∉ M := fun M hM h => by
      rcases Finset.mem_map.mp hM with ⟨M0, hM0, rfl⟩
      rcases Finset.mem_map.mp h with ⟨e', he', heq⟩
      exact havoid M0 hM0 (m1.injective heq ▸ he')
    obtain ⟨i, hi, hu⟩ := hpart (mapE e) (m3 C) ((hm3_el C).mp hC) hav'
    exact ⟨i, Finset.mem_preimage.mpr hi, fun j hj => hu j (Finset.mem_preimage.mp hj)⟩
  · intro e f hef i j
    have hef' : mapE e ≠ mapE f := fun h => hef (Subtype.ext (m1.injective (congrArg Subtype.val h)))
    have hcard_le := hinter (mapE e) (mapE f) hef' i j
    have hsub : (stars6 e i ∩ stars6 f j).map m3 ⊆ stars (mapE e) i ∩ stars (mapE f) j := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨C, hC, rfl⟩
      rcases Finset.mem_inter.mp hC with ⟨h1, h2⟩
      exact Finset.mem_inter.mpr ⟨Finset.mem_preimage.mp h1, Finset.mem_preimage.mp h2⟩
    calc (stars6 e i ∩ stars6 f j).card
        = ((stars6 e i ∩ stars6 f j).map m3).card := (Finset.card_map m3).symm
      _ ≤ (stars (mapE e) i ∩ stars (mapE f) j).card := Finset.card_le_card hsub
      _ ≤ 1 := hcard_le

def mapEqv {α β : Type} (σ : α ≃ β) : Finset α ≃ Finset β where
  toFun s := s.map σ.toEmbedding
  invFun s := s.map σ.symm.toEmbedding
  left_inv s := by ext x; simp
  right_inv s := by ext x; simp

lemma mapEqv_mem {α β : Type} (σ : α ≃ β) (s : Finset α) (x : α) :
    σ x ∈ mapEqv σ s ↔ x ∈ s := by simp [mapEqv]

lemma mapEqv_mem_iff {α β : Type} (σ : α ≃ β) (s : Finset α) (y : β) :
    y ∈ mapEqv σ s ↔ σ.symm y ∈ s := by simpa using mapEqv_mem σ s (σ.symm y)

lemma mapEqv_symm_mem_iff {α β : Type} (σ : α ≃ β) (s : Finset β) (x : α) :
    x ∈ (mapEqv σ).symm s ↔ σ x ∈ s := by simp [mapEqv]

lemma mapEqv_card {α β : Type} (σ : α ≃ β) (s : Finset α) :
    (mapEqv σ s).card = s.card := by simp [mapEqv]

lemma mapEqv_symm_card {α β : Type} (σ : α ≃ β) (s : Finset β) :
    ((mapEqv σ).symm s).card = s.card := by simp [mapEqv]

def permCover6 (σ : Equiv.Perm (Fin 6)) (cov : Cover6) : Cover6 :=
  let e1 := mapEqv σ
  let e2 := mapEqv e1
  let e3 := mapEqv e2
  let e4 := mapEqv e3
  let pe : E6 ≃ E6 :=
    { toFun := fun e => ⟨e1 e.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mapEqv_card σ e.val).trans (Finset.mem_powersetCard.mp e.2).2⟩⟩
      invFun := fun e => ⟨e1.symm e.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mapEqv_symm_card σ e.val).trans (Finset.mem_powersetCard.mp e.2).2⟩⟩
      left_inv := fun e => Subtype.ext (e1.symm_apply_apply e.val)
      right_inv := fun e => Subtype.ext (e1.apply_symm_apply e.val) }
  have hpm : ∀ M, isPM6 (e2 M) ↔ isPM6 M := fun M => by
    constructor
    · rintro ⟨hc, he2, hcov⟩
      refine ⟨(mapEqv_card e1 M).symm.trans hc, fun e he => (mapEqv_card σ e).symm.trans (he2 (e1 e) ((mapEqv_mem e1 M e).mpr he)), fun l => ?_⟩
      obtain ⟨e, ⟨he, hl⟩, hu⟩ := hcov (σ l)
      refine ⟨e1.symm e, ⟨(mapEqv_mem_iff e1 M e).mp he, (mapEqv_symm_mem_iff σ e l).mpr hl⟩, ?_⟩
      rintro e' ⟨he', hl'⟩
      have := hu (e1 e') ⟨(mapEqv_mem e1 M e').mpr he', (mapEqv_mem σ e' l).mpr hl'⟩
      exact (e1.symm_apply_eq.mpr this.symm).symm
    · rintro ⟨hc, he2, hcov⟩
      refine ⟨(mapEqv_card e1 M).trans hc, fun e he => ?_, fun l => ?_⟩
      · exact (mapEqv_symm_card σ e).symm.trans (he2 (e1.symm e) ((mapEqv_mem_iff e1 M e).mp he))
      · obtain ⟨e, ⟨he, hl⟩, hu⟩ := hcov (σ.symm l)
        refine ⟨e1 e, ⟨(mapEqv_mem e1 M e).mpr he, (mapEqv_mem_iff σ e l).mpr hl⟩, ?_⟩
        rintro e' ⟨he', hl'⟩
        have h1 : e1.symm e' ∈ M := (mapEqv_mem_iff e1 M e').mp he'
        have h2 : σ.symm l ∈ e1.symm e' := (mapEqv_symm_mem_iff σ e' (σ.symm l)).mpr (by simpa using hl')
        exact (e1.eq_symm_apply.mp (hu (e1.symm e') ⟨h1, h2⟩).symm).symm
  have hel : ∀ C, isEL6 (e3 C) ↔ isEL6 C := fun C => by
    constructor
    · rintro ⟨hc, hm, hd⟩
      refine ⟨(mapEqv_card e2 C).symm.trans hc, fun M hM => (hpm M).mp (hm (e2 M) ((mapEqv_mem e2 C M).mpr hM)), fun M hM N hN hne => ?_⟩
      have := hd (e2 M) ((mapEqv_mem e2 C M).mpr hM) (e2 N) ((mapEqv_mem e2 C N).mpr hN) (fun h => hne (e2.injective h))
      exact (disjoint_map_iff e1.toEmbedding M N).mp this
    · rintro ⟨hc, hm, hd⟩
      refine ⟨(mapEqv_card e2 C).trans hc, fun M hM => ?_, fun M hM N hN hne => ?_⟩
      · have hM' := (mapEqv_mem_iff e2 C M).mp hM
        have := (hpm (e2.symm M)).mpr (hm (e2.symm M) hM')
        rwa [e2.apply_symm_apply] at this
      · have hM' := (mapEqv_mem_iff e2 C M).mp hM
        have hN' := (mapEqv_mem_iff e2 C N).mp hN
        have := (disjoint_map_iff e1.toEmbedding (e2.symm M) (e2.symm N)).mpr (hd _ hM' _ hN' (fun h => hne (e2.symm.injective h)))
        change Disjoint (e2 (e2.symm M)) (e2 (e2.symm N)) at this
        rwa [e2.apply_symm_apply, e2.apply_symm_apply] at this
  { stars := fun e i => e4 (cov.stars (pe.symm e) i)
    mem_ok := fun e i C hC => by
      have hC' := (mapEqv_mem_iff e3 _ C).mp hC
      obtain ⟨h1, h2⟩ := cov.mem_ok (pe.symm e) i (e3.symm C) hC'
      refine ⟨by have := (hel (e3.symm C)).mpr h1; rwa [e3.apply_symm_apply] at this, fun M hM heM => ?_⟩
      have hM' : e2.symm M ∈ e3.symm C := (mapEqv_symm_mem_iff e2 C (e2.symm M)).mpr (by simpa using hM)
      exact h2 (e2.symm M) hM' ((mapEqv_symm_mem_iff e1 M (pe.symm e).val).mpr (by simpa [pe] using heM))
    match_u := fun e i M hM hav => by
      have hM' : isPM6 (e2.symm M) := (hpm (e2.symm M)).mp (by rwa [e2.apply_symm_apply])
      have hav' : (pe.symm e).val ∉ e2.symm M := fun h =>
        hav (by have := (mapEqv_symm_mem_iff e1 M (pe.symm e).val).mp h; simpa [pe] using this)
      obtain ⟨C, ⟨hCs, hMC⟩, hu⟩ := cov.match_u (pe.symm e) i (e2.symm M) hM' hav'
      refine ⟨e3 C, ⟨(mapEqv_mem e3 _ C).mpr hCs, (mapEqv_mem_iff e2 C M).mpr hMC⟩, ?_⟩
      rintro C' ⟨hC's, hMC'⟩
      have h1 := (mapEqv_mem_iff e3 _ C').mp hC's
      have h2 : e2.symm M ∈ e3.symm C' := (mapEqv_symm_mem_iff e2 C' (e2.symm M)).mpr (by simpa using hMC')
      exact (e3.eq_symm_apply.mp (hu (e3.symm C') ⟨h1, h2⟩).symm).symm
    part_u := fun e C hC hav => by
      have hC' : isEL6 (e3.symm C) := (hel (e3.symm C)).mp (by rwa [e3.apply_symm_apply])
      have hav' : ∀ M ∈ e3.symm C, (pe.symm e).val ∉ M := fun M hM heM =>
        hav (e2 M) ((mapEqv_symm_mem_iff e2 C M).mp hM)
          (by have := (mapEqv_mem e1 M (pe.symm e).val).mpr heM; simpa [pe] using this)
      obtain ⟨i, hi, hu⟩ := cov.part_u (pe.symm e) (e3.symm C) hC' hav'
      exact ⟨i, (mapEqv_mem_iff e3 _ C).mpr hi, fun j hj => hu j ((mapEqv_mem_iff e3 _ C).mp hj)⟩
    inter_le := fun e f hef i j => by
      have hef' : pe.symm e ≠ pe.symm f := fun h => hef (pe.symm.injective h)
      have hle := cov.inter_le (pe.symm e) (pe.symm f) hef' i j
      have heq : e4 (cov.stars (pe.symm e) i) ∩ e4 (cov.stars (pe.symm f) j) =
          e4 (cov.stars (pe.symm e) i ∩ cov.stars (pe.symm f) j) := by
        ext C; simp only [e4, Finset.mem_inter, mapEqv_mem_iff]
      rw [heq]; exact (mapEqv_card e3 _).trans_le hle }

-- ============================================================
-- 2. K_6 Bitmask Generators & SWAR Tables
-- ============================================================

def piv9 (w : Nat) : Nat :=
  let u := w >>> 256; let a := if u == 0 then 0 else 256; let w := if u == 0 then w else u
  let u := w >>> 128; let a := if u == 0 then a else a + 128; let w := if u == 0 then w else u
  let u := w >>> 64;  let a := if u == 0 then a else a + 64;  let w := if u == 0 then w else u
  let u := w >>> 32;  let a := if u == 0 then a else a + 32;  let w := if u == 0 then w else u
  let u := w >>> 16;  let a := if u == 0 then a else a + 16;  let w := if u == 0 then w else u
  let u := w >>> 8;   let a := if u == 0 then a else a + 8;   let w := if u == 0 then w else u
  let u := w >>> 4;   let a := if u == 0 then a else a + 4;   let w := if u == 0 then w else u
  let u := w >>> 2;   let a := if u == 0 then a else a + 2;   let w := if u == 0 then w else u
  if w >>> 1 == 0 then a else a + 1

def piv6 (w : Nat) : Nat :=
  let u := w >>> 32; let a := if u == 0 then 0 else 32; let w := if u == 0 then w else u
  let u := w >>> 16; let a := if u == 0 then a else a + 16; let w := if u == 0 then w else u
  let u := w >>> 8;  let a := if u == 0 then a else a + 8;  let w := if u == 0 then w else u
  let u := w >>> 4;  let a := if u == 0 then a else a + 4;  let w := if u == 0 then w else u
  let u := w >>> 2;  let a := if u == 0 then a else a + 2;  let w := if u == 0 then w else u
  if w >>> 1 == 0 then a else a + 1

def mask344 : Nat := (1 <<< 344) - 1
def mask384 : Nat := (1 <<< 384) - 1
def mask60 : Nat := (1 <<< 60) - 1
def mask56 : Nat := (1 <<< 56) - 1
def mask36 : Nat := (1 <<< 36) - 1

def laneO : Nat :=
  1 ||| (1 <<< 64) ||| (1 <<< 128) ||| (1 <<< 192) ||| (1 <<< 256) ||| (1 <<< 320)
def laneL : Nat := laneO <<< 60
def full384 : Nat :=
  mask60 ||| (mask60 <<< 64) ||| (mask56 <<< 128) ||| (mask56 <<< 192) ||| (mask56 <<< 256) ||| (mask56 <<< 320)

def toLaneMask (m : Nat) : Nat :=
  (m &&& mask60) |||
  (((m >>> 60) &&& mask60) <<< 64) |||
  (((m >>> 120) &&& mask56) <<< 128) |||
  (((m >>> 176) &&& mask56) <<< 192) |||
  (((m >>> 232) &&& mask56) <<< 256) |||
  (((m >>> 288) &&& mask56) <<< 320)

def fiToLB (fi : Nat) : Nat :=
  if fi < 60 then fi
  else if fi < 120 then fi + 4
  else if fi < 176 then fi + 8
  else if fi < 232 then fi + 16
  else if fi < 288 then fi + 24
  else fi + 32

def allEdges : List Nat :=
  (List.range 6).flatMap fun u =>
    ((List.range 6).filter (· > u)).map fun v => (1 <<< u) ||| (1 <<< v)

def genMatchings : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, usedV, acc =>
    if usedV == 63 then [acc]
    else
      let remV := 63 ^^^ usedV
      let uBit := remV ^^^ (remV &&& (remV - 1))
      (allEdges.zipIdx).flatMap fun (e, ei) =>
        if (e &&& uBit) != 0 && (e &&& usedV) == 0 then
          genMatchings fuel (usedV ||| e) (acc ||| (1 <<< ei))
        else []

def allMatchings : List Nat := genMatchings 4 0 0

def allLabels : List (Nat × Nat) :=
  (allMatchings.zipIdx).flatMap fun (m1, i) =>
    ((allMatchings.zipIdx).filter fun (m2, j) => i < j && (m1 &&& m2) == 0).map fun (_, j) => (i, j)

def edgeIdx (e : Nat) : Nat :=
  (allEdges.zipIdx).foldl (fun acc (e', i) => if e' == e then i else acc) 0

def matchIdx (m : Nat) : Nat :=
  (allMatchings.zipIdx).foldl (fun acc (m', i) => if m' == m then i else acc) 0

def permLabTable (p : List Nat) : List Nat :=
  let eMap := allEdges.map fun e =>
    let e' := (List.range 6).foldl (fun acc u => if e.testBit u then acc ||| (1 <<< p.getD u 0) else acc) 0
    edgeIdx e'
  let mMap := allMatchings.map fun m =>
    let m' := (eMap.zipIdx).foldl (fun acc (ei', ei) => if m.testBit ei then acc ||| (1 <<< ei') else acc) 0
    matchIdx m'
  allLabels.map fun (m1, m2) =>
    let r1 := mMap.getD m1 0
    let r2 := mMap.getD m2 0
    let q := if r1 < r2 then (r1, r2) else (r2, r1)
    (allLabels.zipIdx).foldl (fun acc (x, i) => if x == q then i else acc) 0

def rhoLab : List Nat := permLabTable [2, 3, 4, 5, 0, 1]

def req0 : List Nat :=
  (allMatchings.zipIdx).filterMap fun (m, i) => if m.testBit 0 then none else some i

def allowed0 : List (Nat × (Nat × Nat)) :=
  (allLabels.zipIdx).filterMap fun ((m1, m2), li) =>
    if (allMatchings.getD m1 0).testBit 0 || (allMatchings.getD m2 0).testBit 0 then none else some (li, (m1, m2))

def genOF (adj : List (Nat × Nat × Nat)) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, usedM, acc =>
    if usedM == 0 then [acc]
    else
      let uBit := usedM ^^^ (usedM &&& (usedM - 1))
      adj.flatMap fun (li, b1, b2) =>
        if b1 == uBit && (usedM &&& b2) != 0 then
          genOF adj fuel (usedM ^^^ b1 ^^^ b2) (acc ||| (1 <<< li))
        else []

def ofs0Raw : List Nat :=
  let reqMask := req0.foldl (fun a m => a ||| (1 <<< m)) 0
  let adj := allowed0.map fun (li, m1, m2) =>
    let (a, b) := if m1 < m2 then (m1, m2) else (m2, m1)
    (li, 1 <<< a, 1 <<< b)
  genOF adj 7 reqMask 0

def v0M : Nat :=
  (req0.filter fun m =>
    let mm := allMatchings.getD m 0
    !mm.testBit 9 && !mm.testBit 14).headD 0

def v0E : List Nat := allowed0.filterMap fun (li, m1, m2) => if m1 == v0M || m2 == v0M then some li else none

def bsSorted : List (Nat × List Nat) :=
  let ps := v0E.map fun li => (li, ofs0Raw.filter fun f => f.testBit li)
  (ps.filter fun x => x.2.length == 60) ++ (ps.filter fun x => x.2.length == 56)

def v0EOrdered : List Nat := bsSorted.map Prod.fst
def ofs0 : List Nat := (bsSorted.map Prod.snd).flatten
def a0Ordered : List Nat :=
  v0EOrdered ++ ((allowed0.map Prod.fst).filter fun li => !v0EOrdered.contains li)

def packDC (w : Nat) : Nat → List Nat → Nat
  | 0, _ => 0
  | _, [] => 0
  | _, [x] => x
  | fuel + 1, xs =>
    let n := xs.length / 2
    packDC w fuel (xs.take n) ||| (packDC w fuel (xs.drop n) <<< (w * n))

def bitsOf60 : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | k + 1, x, acc =>
    if x == 0 then acc
    else let i := piv6 x; bitsOf60 k (x ^^^ (1 <<< i)) (i :: acc)

def bl0 : List Nat :=
  (List.range 60).map fun li =>
    if a0Ordered.contains li then
      (ofs0.zipIdx).foldl (fun acc (f, fi) => if f.testBit li then acc ||| (1 <<< fi) else acc) 0
    else 0

def rhoInv (li : Nat) : Nat := rhoLab.getD (rhoLab.getD li 0) 0
def bl9 : List Nat := (List.range 60).map fun li => bl0.getD (rhoInv li) 0
def bl14 : List Nat := (List.range 60).map fun li => bl0.getD (rhoLab.getD li 0) 0

def pad384 (xs : List Nat) : List Nat :=
  (xs.take 60) ++ [0,0,0,0] ++
  ((xs.drop 60).take 60) ++ [0,0,0,0] ++
  ((xs.drop 120).take 56) ++ [0,0,0,0,0,0,0,0] ++
  ((xs.drop 176).take 56) ++ [0,0,0,0,0,0,0,0] ++
  ((xs.drop 232).take 56) ++ [0,0,0,0,0,0,0,0] ++
  ((xs.drop 288).take 56) ++ [0,0,0,0,0,0,0,0]

def disjTab384 : Nat :=
  packDC 384 10 (pad384 (ofs0.map fun f =>
    toLaneMask (mask344 ^^^ (bitsOf60 7 f []).foldl (fun acc li => acc ||| bl0.getD li 0) 0)))

def c09Tab384 : Nat :=
  packDC 384 10 (pad384 (ofs0.map fun f =>
    let (_, bad) := (bitsOf60 7 f []).foldl (fun (seen, bad) li =>
      let b := bl9.getD li 0; (seen ||| b, bad ||| (seen &&& b))) (0, 0)
    toLaneMask (mask344 ^^^ bad)))

def c014Tab384 : Nat :=
  packDC 384 10 (pad384 (ofs0.map fun f =>
    let (_, bad) := (bitsOf60 7 f []).foldl (fun (seen, bad) li =>
      let b := bl14.getD li 0; (seen ||| b, bad ||| (seen &&& b))) (0, 0)
    toLaneMask (mask344 ^^^ bad)))

def byPtTab384 : Nat := packDC 384 7 (a0Ordered.map fun li => toLaneMask (bl0.getD li 0))

def ptMaskTab384 : Nat :=
  packDC 36 10 (pad384 (ofs0.map fun f =>
    (a0Ordered.zipIdx).foldl (fun acc (li, pi) => if f.testBit li then acc ||| (1 <<< pi) else acc) 0))

def ofs0Tab : Nat := packDC 60 10 ofs0
def bl0Tab : Nat := packDC 344 7 bl0

def applyLabPack (ltPack : Nat) (f : Nat) : Nat :=
  (bitsOf60 7 f []).foldl (fun acc li => acc ||| (1 <<< ((ltPack >>> (6 * li)) &&& 63))) 0

def ofs0IdxPack (blT : Nat) (f : Nat) : Nat :=
  piv9 ((bitsOf60 7 f []).foldl (fun acc li => acc &&& ((blT >>> (344 * li)) &&& mask344)) mask344)

def permRowList (p : List Nat) : List Nat :=
  let ltPack := packDC 6 7 (permLabTable p)
  let blT := bl0Tab
  ofs0.map fun f => ofs0IdxPack blT (applyLabPack ltPack f)

def packRowPerm (xs : List Nat) : Nat := packDC 9 10 xs

def gSwap01 : Nat := packRowPerm (permRowList [1, 0, 2, 3, 4, 5])
def gC4 : Nat := packRowPerm (permRowList [0, 1, 3, 4, 5, 2])
def gC3 : Nat := packRowPerm (permRowList [0, 1, 2, 4, 5, 3])
def gT45 : Nat := packRowPerm (permRowList [0, 1, 2, 3, 5, 4])
def tau1Tab : Nat := packRowPerm (permRowList [0, 1, 2, 4, 3, 5])
def tau2Tab : Nat := packRowPerm (permRowList [0, 1, 2, 5, 4, 3])

def applyGensMask (gens : List Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, todo, acc =>
    if todo == 0 then acc
    else
      let i := piv9 todo
      let acc' := gens.foldl (fun a g => a ||| (1 <<< ((g >>> (9 * i)) &&& 511))) acc
      applyGensMask gens k (todo ^^^ (1 <<< i)) acc'

def orbClosure (gens : List Nat) : Nat → Nat → Nat → Nat
  | 0, _, seen => seen
  | k + 1, front, seen =>
    if front == 0 then seen
    else
      let nxt := applyGensMask gens 50 front 0
      let newly := nxt &&& (mask344 ^^^ seen)
      orbClosure gens k newly (seen ||| newly)

def popCountBits : Nat → Nat → Nat → Nat
  | 0, _, c => c
  | k + 1, m, c => if m == 0 then c else popCountBits k (m &&& (m - 1)) (c + 1)

def insBy {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insBy le x ys

def insSort {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insBy le x (insSort le xs)

def getRowOrbs : List (Nat × Nat × Nat) :=
  let gens := [gSwap01, gC4, gC3, gT45]
  let go := (List.range 344).foldl (fun (seen, acc) i =>
    if seen.testBit i then (seen, acc)
    else
      let orb := orbClosure gens 10 (1 <<< i) (1 <<< i)
      let cnt := popCountBits 50 orb 0
      let rep := piv9 (orb ^^^ (orb &&& (orb - 1)))
      (seen ||| orb, (cnt, rep, orb) :: acc)) (0, [])
  insSort (fun a b => a.1 > b.1 || (a.1 == b.1 && a.2.1 <= b.2.1)) go.2

def orbIdxAux (orbs : List (Nat × Nat × Nat)) (fi : Nat) : Nat :=
  (orbs.zipIdx).foldl (fun acc ((_, _, om), idx) => if om.testBit fi then idx else acc) 0

def orbIdx (fi : Nat) : Nat := orbIdxAux getRowOrbs fi

def rowKeyTab : Nat :=
  let orbs := getRowOrbs
  packDC 13 10 ((List.range 344).map fun fi => orbIdxAux orbs fi * 512 + fi)

def perms4 : List (List Nat) :=
  let s := [2, 3, 4, 5]
  s.flatMap fun a => (s.filter (· != a)).flatMap fun b =>
    (s.filter fun x => x != a && x != b).flatMap fun c =>
      (s.filter fun x => x != a && x != b && x != c).map fun d => [a, b, c, d]

def stabPerms : List (List Nat) :=
  perms4.map (fun r => 0 :: 1 :: r) ++ perms4.map (fun r => 1 :: 0 :: r)

def stabLabTabs : List Nat :=
  stabPerms.map fun p => packDC 6 7 (permLabTable p)

def sort6 (xs : List Nat) : List Nat := insSort (· <= ·) xs

def lexLt : List Nat → List Nat → Bool
  | [], _ => false
  | _, [] => false
  | a :: as, b :: bs => if a < b then true else if a > b then false else lexLt as bs

def bOff : Nat → Nat
  | 0 => 0 | 1 => 60 | 2 => 120 | 3 => 176 | 4 => 232 | _ => 288
def bMask (k : Nat) : Nat := if k < 2 then mask60 else mask56

def enumLoop (f : Nat → List (List Nat) → List (List Nat)) (off : Nat) :
    Nat → Nat → List (List Nat) → List (List Nat)
  | 0, _, ac => ac
  | lf + 1, m, ac =>
    if m == 0 then ac
    else
      let bi := piv6 m
      enumLoop f off lf (m ^^^ (1 <<< bi)) (f (off + bi) ac)

def enumRep (dTab : Nat) : Nat → Nat → Nat → List Nat → List (List Nat) → List (List Nat)
  | 0, _, _, _, acc => acc
  | fuel + 1, b, a, cur, acc =>
    if b == 0 then cur :: acc
    else
      let k := piv6 (b ^^^ (b &&& (b - 1)))
      let shift := 64 * k
      let c := (a >>> shift) &&& bMask k
      let off := bOff k
      enumLoop (fun fi ac =>
        let lb := fiToLB fi
        let di := (dTab >>> (384 * lb)) &&& mask384
        enumRep dTab fuel (b ^^^ (1 <<< k)) (a &&& di) (fi :: cur) ac) off 61 c acc

def rawLeavesAux (orbs : List (Nat × Nat × Nat)) : List (List Nat) :=
  let dTab := disjTab384
  let (_, out) := orbs.foldl (fun (allowed, acc) (_, rep, orbMask) =>
    let rlb := fiToLB rep
    let rkm := rlb / 64
    let initA := allowed &&& ((dTab >>> (384 * rlb)) &&& mask384)
    let leaves := (enumRep dTab 7 (63 ^^^ (1 <<< rkm)) initA [rep] []).reverse
    (allowed &&& (mask384 ^^^ toLaneMask orbMask), acc ++ leaves)) (full384, [])
  out

def rawLeaves : List (List Nat) := rawLeavesAux getRowOrbs

def isKilledBy (rkTab oTab blT : Nat) (slTabs : List Nat) (F : List Nat) (pi : Nat) : Bool :=
  let ltPack := slTabs.getD pi 0
  let kF := sort6 (F.map fun fi => (rkTab >>> (13 * fi)) &&& 8191)
  let kP := sort6 (F.map fun fi =>
    let fMask := (oTab >>> (60 * fi)) &&& mask60
    let fi' := ofs0IdxPack blT (applyLabPack ltPack fMask)
    (rkTab >>> (13 * fi')) &&& 8191)
  lexLt kP kF

def shiftOf (u : Nat) : Nat :=
  if (u &&& ((1 <<< 192) - 1)) != 0 then
    if (u &&& (1 <<< 60)) != 0 then 0
    else if (u &&& (1 <<< 124)) != 0 then 64 else 128
  else
    if (u &&& (1 <<< 252)) != 0 then 192
    else if (u &&& (1 <<< 316)) != 0 then 256 else 320

def checkSWAR (dTab c09 c014 bpTab pmTab : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, _, _, _, _, _ => 0
  | fuel + 1, mode, pool, r1, a1, i1, r2, a2, i2, cert =>
    if mode == 0 then
      let w1 := a1 ||| i1
      if ((laneL - w1) &&& laneL) != 0 then cert
      else
        let u1 := (laneL - (w1 &&& (w1 - laneO))) &&& laneL
        if u1 != 0 then
          let shift := shiftOf u1
          let lb := shift + piv6 ((w1 >>> shift) &&& mask60)
          checkSWAR dTab c09 c014 bpTab pmTab fuel 0 0
            (r1 ^^^ (r1 &&& (pmTab >>> (36 * lb)))) (a1 &&& (dTab >>> (384 * lb))) (i1 ||| (3 <<< shift))
            r2 (a2 &&& (c09 >>> (384 * lb))) i2 cert
        else
          let w2 := a2 ||| i2
          if ((laneL - w2) &&& laneL) != 0 then cert
          else
            let u2 := (laneL - (w2 &&& (w2 - laneO))) &&& laneL
            if u2 != 0 then
              let shift := shiftOf u2
              let lb := shift + piv6 ((w2 >>> shift) &&& mask60)
              checkSWAR dTab c09 c014 bpTab pmTab fuel 0 0
                r1 (a1 &&& (c014 >>> (384 * lb))) i1
                (r2 ^^^ (r2 &&& (pmTab >>> (36 * lb)))) (a2 &&& (dTab >>> (384 * lb))) (i2 ||| (3 <<< shift)) cert
            else
              let tag := cert % 72
              let cert' := cert / 72
              if tag < 36 then
                if !r1.testBit tag then 0
                else
                  let c := a1 &&& (bpTab >>> (384 * tag))
                  if c == 0 then cert'
                  else checkSWAR dTab c09 c014 bpTab pmTab fuel 1 c r1 a1 i1 r2 a2 i2 cert'
              else
                let p := tag - 36
                if !r2.testBit p then 0
                else
                  let c := a2 &&& (bpTab >>> (384 * p))
                  if c == 0 then cert'
                  else checkSWAR dTab c09 c014 bpTab pmTab fuel 2 c r1 a1 i1 r2 a2 i2 cert'
    else if mode == 1 then
      let lb := piv9 pool
      let pool' := pool ^^^ (1 <<< lb)
      let shift := lb &&& 0x1c0
      let r1' := r1 ^^^ (r1 &&& (pmTab >>> (36 * lb)))
      let a1' := a1 &&& (dTab >>> (384 * lb))
      let i1' := i1 ||| (3 <<< shift)
      let a2' := a2 &&& (c09 >>> (384 * lb))
      if pool' == 0 then
        checkSWAR dTab c09 c014 bpTab pmTab fuel 0 0 r1' a1' i1' r2 a2' i2 cert
      else
        let cert' := checkSWAR dTab c09 c014 bpTab pmTab fuel 0 0 r1' a1' i1' r2 a2' i2 cert
        if cert' == 0 then 0
        else checkSWAR dTab c09 c014 bpTab pmTab fuel 1 pool' r1 a1 i1 r2 a2 i2 cert'
    else
      let lb := piv9 pool
      let pool' := pool ^^^ (1 <<< lb)
      let shift := lb &&& 0x1c0
      let a1' := a1 &&& (c014 >>> (384 * lb))
      let r2' := r2 ^^^ (r2 &&& (pmTab >>> (36 * lb)))
      let a2' := a2 &&& (dTab >>> (384 * lb))
      let i2' := i2 ||| (3 <<< shift)
      if pool' == 0 then
        checkSWAR dTab c09 c014 bpTab pmTab fuel 0 0 r1 a1' i1 r2' a2' i2' cert
      else
        let cert' := checkSWAR dTab c09 c014 bpTab pmTab fuel 0 0 r1 a1' i1 r2' a2' i2' cert
        if cert' == 0 then 0
        else checkSWAR dTab c09 c014 bpTab pmTab fuel 2 pool' r1 a1 i1 r2 a2 i2 cert'

-- ============================================================
-- 3. Bitwise & SWAR Soundness Lemmas
-- ============================================================

lemma piv6_spec {w : Nat} (hw : w ≠ 0) (hlt : w < 2^64) :
    piv6 w < 64 ∧ w.testBit (piv6 w) = true ∧ ∀ j, piv6 w < j → w.testBit j = false := by
  have step : ∀ k (x : Nat), x ≠ 0 → x < 2^(2*k) →
      let u := x >>> k
      (if u == 0 then x else u) ≠ 0 ∧ (if u == 0 then x else u) < 2^k ∧
      ∀ b < k, (if u == 0 then x else u).testBit b = x.testBit ((if u == 0 then 0 else k) + b) ∧
      (u == 0 → ∀ j, k ≤ j → x.testBit j = false) := by
    intro k x hx hlt'
    by_cases hu : x >>> k = 0
    · simp only [hu, beq_self_eq_true, ↓reduceIte, zero_add]
      refine ⟨hx, ?_, fun b _ => ⟨trivial, fun _ j hj => ?_⟩⟩
      · by_contra hge
        have h1 : 1 ≤ x / 2^k := Nat.div_pos (Nat.not_lt.mp hge) (Nat.two_pow_pos k)
        rw [Nat.shiftRight_eq_div_pow] at hu; omega
      · rw [Nat.testBit_eq_false_of_lt]
        have h1 : x < 2^k := by
          by_contra hge
          have : 1 ≤ x / 2^k := Nat.div_pos (Nat.not_lt.mp hge) (Nat.two_pow_pos k)
          rw [Nat.shiftRight_eq_div_pow] at hu; omega
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hj)
    · simp only [beq_iff_eq, hu, ↓reduceIte]
      refine ⟨hu, ?_, fun b _ => ⟨?_, fun h => False.elim h⟩⟩
      · rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add]
        simpa [two_mul] using hlt'
      · rw [Nat.testBit_shiftRight]
  -- Unroll the 6 steps cleanly using the single step lemma!
  unfold piv6
  have h1 := step 32 w hw (by simpa using hlt)
  dsimp only at h1
  set a1 := if (w >>> 32 == 0) = true then 0 else 32
  set w1 := if (w >>> 32 == 0) = true then w else w >>> 32
  have h2 := step 16 w1 h1.1 (by simpa using h1.2.1)
  dsimp only at h2
  set a2 := if (w1 >>> 16 == 0) = true then 0 else 16
  set w2 := if (w1 >>> 16 == 0) = true then w1 else w1 >>> 16
  have h3 := step 8 w2 h2.1 (by simpa using h2.2.1)
  dsimp only at h3
  set a3 := if (w2 >>> 8 == 0) = true then 0 else 8
  set w3 := if (w2 >>> 8 == 0) = true then w2 else w2 >>> 8
  have h4 := step 4 w3 h3.1 (by simpa using h3.2.1)
  dsimp only at h4
  set a4 := if (w3 >>> 4 == 0) = true then 0 else 4
  set w4 := if (w3 >>> 4 == 0) = true then w3 else w3 >>> 4
  have h5 := step 2 w4 h4.1 (by simpa using h4.2.1)
  dsimp only at h5
  set a5 := if (w4 >>> 2 == 0) = true then 0 else 2
  set w5 := if (w4 >>> 2 == 0) = true then w4 else w4 >>> 2
  have h6 := step 1 w5 h5.1 (by simpa using h5.2.1)
  dsimp only at h6
  set a6 := if (w5 >>> 1 == 0) = true then 0 else 1
  set w6 := if (w5 >>> 1 == 0) = true then w5 else w5 >>> 1
  have hw6 : w6 = 1 := by have := h6.1; have := h6.2.1; omega
  have ha_eq : (if (w5 >>> 1 == 0) = true then a1 + a2 + a3 + a4 + a5 else a1 + a2 + a3 + a4 + a5 + 1) =
      a1 + a2 + a3 + a4 + a5 + a6 := by
    dsimp only [a6]; split <;> omega
  have hsum_eq : (let a := a1
      let a := if (w1 >>> 16 == 0) = true then a else a + 16
      let a := if (w2 >>> 8 == 0) = true then a else a + 8
      let a := if (w3 >>> 4 == 0) = true then a else a + 4
      let a := if (w4 >>> 2 == 0) = true then a else a + 2
      if (w5 >>> 1 == 0) = true then a else a + 1) = a1 + a2 + a3 + a4 + a5 + a6 := by
    dsimp only [a2, a3, a4, a5, a6]; split <;> split <;> split <;> split <;> split <;> omega
  rw [hsum_eq]
  have ha1 : a1 = 0 ∨ a1 = 32 := by dsimp [a1]; split <;> simp
  have ha2 : a2 = 0 ∨ a2 = 16 := by dsimp [a2]; split <;> simp
  have ha3 : a3 = 0 ∨ a3 = 8 := by dsimp [a3]; split <;> simp
  have ha4 : a4 = 0 ∨ a4 = 4 := by dsimp [a4]; split <;> simp
  have ha5 : a5 = 0 ∨ a5 = 2 := by dsimp [a5]; split <;> simp
  have ha6 : a6 = 0 ∨ a6 = 1 := by dsimp [a6]; split <;> simp
  refine ⟨by omega, ?_, ?_⟩
  · have b6 : w5.testBit a6 = true := by
      have := (h6.2.2 0 (by omega)).1; rw [hw6] at this; simpa using this.symm
    have b5 : w4.testBit (a5 + a6) = true := by
      rw [← (h5.2.2 a6 (by omega)).1]; exact b6
    have b4 : w3.testBit (a4 + (a5 + a6)) = true := by
      rw [← (h4.2.2 (a5 + a6) (by omega)).1]; exact b5
    have b3 : w2.testBit (a3 + (a4 + (a5 + a6))) = true := by
      rw [← (h3.2.2 (a4 + (a5 + a6)) (by omega)).1]; exact b4
    have b2 : w1.testBit (a2 + (a3 + (a4 + (a5 + a6)))) = true := by
      rw [← (h2.2.2 (a3 + (a4 + (a5 + a6))) (by omega)).1]; exact b3
    have b1 : w.testBit (a1 + (a2 + (a3 + (a4 + (a5 + a6))))) = true := by
      rw [← (h1.2.2 (a2 + (a3 + (a4 + (a5 + a6)))) (by omega)).1]; exact b2
    simpa [Nat.add_assoc] using b1
  · intro j hj
    by_cases hlt1 : j < 64
    · by_cases h1j : a1 + 32 ≤ j
      · have h0 : w >>> 32 = 0 := by
          by_cases h : w >>> 32 = 0
          · exact h
          · exfalso; have : a1 = 32 := by simp [a1, h]
            omega
        exact (h1.2.2 0 (by omega)).2 (by simp [h0]) j (by omega)
      · have hj1 : j - a1 < 32 := by omega
        have heq1 : a1 + (j - a1) = j := by omega
        rw [← heq1, ← (h1.2.2 (j - a1) hj1).1]
        set j1 := j - a1
        by_cases h2j : a2 + 16 ≤ j1
        · have h0 : w1 >>> 16 = 0 := by
            by_cases h : w1 >>> 16 = 0
            · exact h
            · exfalso; have : a2 = 16 := by simp [a2, h]
              omega
          exact (h2.2.2 0 (by omega)).2 (by simp [h0]) j1 (by omega)
        · have hj2 : j1 - a2 < 16 := by omega
          have heq2 : a2 + (j1 - a2) = j1 := by omega
          rw [← heq2, ← (h2.2.2 (j1 - a2) hj2).1]
          set j2 := j1 - a2
          by_cases h3j : a3 + 8 ≤ j2
          · have h0 : w2 >>> 8 = 0 := by
              by_cases h : w2 >>> 8 = 0
              · exact h
              · exfalso; have : a3 = 8 := by simp [a3, h]
                omega
            exact (h3.2.2 0 (by omega)).2 (by simp [h0]) j2 (by omega)
          · have hj3 : j2 - a3 < 8 := by omega
            have heq3 : a3 + (j2 - a3) = j2 := by omega
            rw [← heq3, ← (h3.2.2 (j2 - a3) hj3).1]
            set j3 := j2 - a3
            by_cases h4j : a4 + 4 ≤ j3
            · have h0 : w3 >>> 4 = 0 := by
                by_cases h : w3 >>> 4 = 0
                · exact h
                · exfalso; have : a4 = 4 := by simp [a4, h]
                  omega
              exact (h4.2.2 0 (by omega)).2 (by simp [h0]) j3 (by omega)
            · have hj4 : j3 - a4 < 4 := by omega
              have heq4 : a4 + (j3 - a4) = j3 := by omega
              rw [← heq4, ← (h4.2.2 (j3 - a4) hj4).1]
              set j4 := j3 - a4
              by_cases h5j : a5 + 2 ≤ j4
              · have h0 : w4 >>> 2 = 0 := by
                  by_cases h : w4 >>> 2 = 0
                  · exact h
                  · exfalso; have : a5 = 2 := by simp [a5, h]
                    omega
                exact (h5.2.2 0 (by omega)).2 (by simp [h0]) j4 (by omega)
              · have hj5 : j4 - a5 < 2 := by omega
                have heq5 : a5 + (j4 - a5) = j4 := by omega
                rw [← heq5, ← (h5.2.2 (j4 - a5) hj5).1]
                set j5 := j4 - a5
                have h0 : w5 >>> 1 = 0 := by
                  by_cases h : w5 >>> 1 = 0
                  · exact h
                  · exfalso; have : a6 = 1 := by simp [a6, h]
                    omega
                exact (h6.2.2 0 (by omega)).2 (by simp [h0]) j5 (by omega)
    · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hlt1)))

lemma piv9_testBit {w : Nat} (hw : w ≠ 0) (hlt : w < Nat.pow 2 512) :
    piv9 w < 512 ∧ w.testBit (piv9 w) = true := by
  have step : ∀ k (x : Nat), x ≠ 0 → x < 2^(2*k) →
      let u := x >>> k
      (if u == 0 then x else u) ≠ 0 ∧ (if u == 0 then x else u) < 2^k ∧
      ∀ b < k, (if u == 0 then x else u).testBit b = x.testBit ((if u == 0 then 0 else k) + b) := by
    intro k x hx hlt'
    by_cases hu : x >>> k = 0
    · simp only [hu, beq_self_eq_true, ↓reduceIte, zero_add]
      refine ⟨hx, ?_, fun _ _ => trivial⟩
      by_contra hge
      have : 1 ≤ x / 2^k := Nat.div_pos (Nat.not_lt.mp hge) (Nat.two_pow_pos k)
      rw [Nat.shiftRight_eq_div_pow] at hu; omega
    · simp only [beq_iff_eq, hu, ↓reduceIte]
      refine ⟨hu, ?_, fun _ _ => Nat.testBit_shiftRight _⟩
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add]
      simpa [two_mul] using hlt'
  unfold piv9
  have hlt' : w < 2^(2 * 256) := hlt
  have h1 := step 256 w hw hlt'; dsimp only at h1
  set a1 := if (w >>> 256 == 0) = true then 0 else 256
  set w1 := if (w >>> 256 == 0) = true then w else w >>> 256
  have h2 := step 128 w1 h1.1 (by simpa using h1.2.1); dsimp only at h2
  set a2 := if (w1 >>> 128 == 0) = true then 0 else 128
  set w2 := if (w1 >>> 128 == 0) = true then w1 else w1 >>> 128
  have h3 := step 64 w2 h2.1 (by simpa using h2.2.1); dsimp only at h3
  set a3 := if (w2 >>> 64 == 0) = true then 0 else 64
  set w3 := if (w2 >>> 64 == 0) = true then w2 else w2 >>> 64
  have h4 := step 32 w3 h3.1 (by simpa using h3.2.1); dsimp only at h4
  set a4 := if (w3 >>> 32 == 0) = true then 0 else 32
  set w4 := if (w3 >>> 32 == 0) = true then w3 else w3 >>> 32
  have h5 := step 16 w4 h4.1 (by simpa using h4.2.1); dsimp only at h5
  set a5 := if (w4 >>> 16 == 0) = true then 0 else 16
  set w5 := if (w4 >>> 16 == 0) = true then w4 else w4 >>> 16
  have h6 := step 8 w5 h5.1 (by simpa using h5.2.1); dsimp only at h6
  set a6 := if (w5 >>> 8 == 0) = true then 0 else 8
  set w6 := if (w5 >>> 8 == 0) = true then w5 else w5 >>> 8
  have h7 := step 4 w6 h6.1 (by simpa using h6.2.1); dsimp only at h7
  set a7 := if (w6 >>> 4 == 0) = true then 0 else 4
  set w7 := if (w6 >>> 4 == 0) = true then w6 else w6 >>> 4
  have h8 := step 2 w7 h7.1 (by simpa using h7.2.1); dsimp only at h8
  set a8 := if (w7 >>> 2 == 0) = true then 0 else 2
  set w8 := if (w7 >>> 2 == 0) = true then w7 else w7 >>> 2
  have h9 := step 1 w8 h8.1 (by simpa using h8.2.1); dsimp only at h9
  set a9 := if (w8 >>> 1 == 0) = true then 0 else 1
  set w9 := if (w8 >>> 1 == 0) = true then w8 else w8 >>> 1
  have hw9 : w9 = 1 := by have := h9.1; have := h9.2.1; omega
  have ha1 : a1 = 0 ∨ a1 = 256 := by dsimp [a1]; split <;> simp
  have ha2 : a2 = 0 ∨ a2 = 128 := by dsimp [a2]; split <;> simp
  have ha3 : a3 = 0 ∨ a3 = 64 := by dsimp [a3]; split <;> simp
  have ha4 : a4 = 0 ∨ a4 = 32 := by dsimp [a4]; split <;> simp
  have ha5 : a5 = 0 ∨ a5 = 16 := by dsimp [a5]; split <;> simp
  have ha6 : a6 = 0 ∨ a6 = 8 := by dsimp [a6]; split <;> simp
  have ha7 : a7 = 0 ∨ a7 = 4 := by dsimp [a7]; split <;> simp
  have ha8 : a8 = 0 ∨ a8 = 2 := by dsimp [a8]; split <;> simp
  have ha9 : a9 = 0 ∨ a9 = 1 := by dsimp [a9]; split <;> simp
  have hsum : (let a := a1
      let a := if (w1 >>> 128 == 0) = true then a else a + 128
      let a := if (w2 >>> 64 == 0) = true then a else a + 64
      let a := if (w3 >>> 32 == 0) = true then a else a + 32
      let a := if (w4 >>> 16 == 0) = true then a else a + 16
      let a := if (w5 >>> 8 == 0) = true then a else a + 8
      let a := if (w6 >>> 4 == 0) = true then a else a + 4
      let a := if (w7 >>> 2 == 0) = true then a else a + 2
      if (w8 >>> 1 == 0) = true then a else a + 1) =
      a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + a9))))))) := by
    have hs : ∀ (b : Bool) (x d : Nat), (if b = true then x else x + d) = x + (if b = true then 0 else d) := fun b x d => by
      cases b <;> simp
    dsimp only [a2, a3, a4, a5, a6, a7, a8, a9]
    rw [hs, hs, hs, hs, hs, hs, hs, hs]
    omega
  rw [hsum]
  refine ⟨by omega, ?_⟩
  have b9 : w8.testBit a9 = true := by have := h9.2.2 0 (by omega); rw [hw9] at this; simpa using this.symm
  have b8 : w7.testBit (a8 + a9) = true := by rw [← h8.2.2 _ (by omega)]; exact b9
  have b7 : w6.testBit (a7 + (a8 + a9)) = true := by rw [← h7.2.2 _ (by omega)]; exact b8
  have b6 : w5.testBit (a6 + (a7 + (a8 + a9))) = true := by rw [← h6.2.2 _ (by omega)]; exact b7
  have b5 : w4.testBit (a5 + (a6 + (a7 + (a8 + a9)))) = true := by rw [← h5.2.2 _ (by omega)]; exact b6
  have b4 : w3.testBit (a4 + (a5 + (a6 + (a7 + (a8 + a9))))) = true := by rw [← h4.2.2 _ (by omega)]; exact b5
  have b3 : w2.testBit (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + a9)))))) = true := by rw [← h3.2.2 _ (by omega)]; exact b4
  have b2 : w1.testBit (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + a9))))))) = true := by rw [← h2.2.2 _ (by omega)]; exact b3
  rw [← h1.2.2 _ (by omega)]; exact b2

-- 6-lane SWAR arithmetic soundness!
def laneOf (w k : Nat) : Nat := (w >>> (64 * k)) % 2^64

def B384 : Nat := 1 <<< 384

lemma B384_eq : B384 = Nat.pow 2 384 := by unfold B384; rw [Nat.shiftLeft_eq, one_mul]; rfl

lemma laneOf_add_mul (x y : Nat) (hx : x < 2^64) :
    (x + y * 2^64) % 2^64 = x ∧ (x + y * 2^64) / 2^64 = y := by
  constructor
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
  · rw [Nat.add_mul_div_right _ _ (by norm_num), Nat.div_eq_of_lt hx, zero_add]

lemma lane_sum_eq {w : Nat} (hw : w < B384) :
    w = laneOf w 0 + (laneOf w 1 + (laneOf w 2 + (laneOf w 3 + (laneOf w 4 + laneOf w 5 * 2^64) * 2^64) * 2^64) * 2^64) * 2^64 := by
  have hdiv : ∀ n : Nat, n = n % 2^64 + (n / 2^64) * 2^64 := fun n => by
    rw [mul_comm]; exact (Nat.mod_add_div n (2^64)).symm
  have hdiv_step : ∀ x k : Nat, x / 2^(64 * (k + 1)) = (x / 2^(64 * k)) / 2^64 := fun x k => by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; ring_nf
  simp only [laneOf, Nat.shiftRight_eq_div_pow]
  have e0 : w / 2^(64 * 0) = w := by simp
  have h5 : w / 2^(64 * 5) < 2^64 := by
    rw [B384_eq] at hw
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    exact hw
  rw [Nat.mod_eq_of_lt h5]
  have s4 := hdiv (w / 2^(64 * 4)); rw [← hdiv_step w 4] at s4
  have s3 := hdiv (w / 2^(64 * 3)); rw [← hdiv_step w 3] at s3
  have s2 := hdiv (w / 2^(64 * 2)); rw [← hdiv_step w 2] at s2
  have s1 := hdiv (w / 2^(64 * 1)); rw [← hdiv_step w 1] at s1
  have s0 := hdiv (w / 2^(64 * 0)); rw [← hdiv_step w 0] at s0
  rw [← s4, ← s3, ← s2, ← s1, ← s0, e0]

lemma lane_sub_eq {a b : Nat} (ha : a < B384) (hb : b < B384)
    (hle : ∀ k < 6, laneOf b k ≤ laneOf a k) :
    ∀ k < 6, laneOf (a - b) k = laneOf a k - laneOf b k := by
  set d0 := laneOf a 0 - laneOf b 0
  set d1 := laneOf a 1 - laneOf b 1
  set d2 := laneOf a 2 - laneOf b 2
  set d3 := laneOf a 3 - laneOf b 3
  set d4 := laneOf a 4 - laneOf b 4
  set d5 := laneOf a 5 - laneOf b 5
  have hd : ∀ k < 6, laneOf a k - laneOf b k < 2^64 := fun k _ =>
    lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (by norm_num))
  have lt0 : d0 < 2^64 := hd 0 (by omega)
  have lt1 : d1 < 2^64 := hd 1 (by omega)
  have lt2 : d2 < 2^64 := hd 2 (by omega)
  have lt3 : d3 < 2^64 := hd 3 (by omega)
  have lt4 : d4 < 2^64 := hd 4 (by omega)
  have lt5 : d5 < 2^64 := hd 5 (by omega)
  have hD : a - b = d0 + (d1 + (d2 + (d3 + (d4 + d5 * 2^64) * 2^64) * 2^64) * 2^64) * 2^64 := by
    have hstep : ∀ x1 y1 x2 y2 : Nat, y1 ≤ x1 → y2 ≤ x2 →
        (x1 + x2 * 2^64) - (y1 + y2 * 2^64) = (x1 - y1) + (x2 - y2) * 2^64 := by
      intro x1 y1 x2 y2 h1 h2
      have hmul : y2 * 2^64 ≤ x2 * 2^64 := Nat.mul_le_mul_right _ h2
      omega
    rw [lane_sum_eq ha, lane_sum_eq hb]
    have l0 := hle 0 (by omega); have l1 := hle 1 (by omega); have l2 := hle 2 (by omega)
    have l3 := hle 3 (by omega); have l4 := hle 4 (by omega); have l5 := hle 5 (by omega)
    have m4 : laneOf b 4 + laneOf b 5 * 2^64 ≤ laneOf a 4 + laneOf a 5 * 2^64 :=
      Nat.add_le_add l4 (Nat.mul_le_mul_right _ l5)
    have m3 : laneOf b 3 + (laneOf b 4 + laneOf b 5 * 2^64) * 2^64 ≤ laneOf a 3 + (laneOf a 4 + laneOf a 5 * 2^64) * 2^64 :=
      Nat.add_le_add l3 (Nat.mul_le_mul_right _ m4)
    have m2 : laneOf b 2 + (laneOf b 3 + (laneOf b 4 + laneOf b 5 * 2^64) * 2^64) * 2^64 ≤
              laneOf a 2 + (laneOf a 3 + (laneOf a 4 + laneOf a 5 * 2^64) * 2^64) * 2^64 :=
      Nat.add_le_add l2 (Nat.mul_le_mul_right _ m3)
    have m1 : laneOf b 1 + (laneOf b 2 + (laneOf b 3 + (laneOf b 4 + laneOf b 5 * 2^64) * 2^64) * 2^64) * 2^64 ≤
              laneOf a 1 + (laneOf a 2 + (laneOf a 3 + (laneOf a 4 + laneOf a 5 * 2^64) * 2^64) * 2^64) * 2^64 :=
      Nat.add_le_add l1 (Nat.mul_le_mul_right _ m2)
    rw [hstep _ _ _ _ l0 m1, hstep _ _ _ _ l1 m2, hstep _ _ _ _ l2 m3, hstep _ _ _ _ l3 m4, hstep _ _ _ _ l4 l5]
  have h0 := laneOf_add_mul d0 (d1 + (d2 + (d3 + (d4 + d5 * 2^64) * 2^64) * 2^64) * 2^64) lt0
  have h1 := laneOf_add_mul d1 (d2 + (d3 + (d4 + d5 * 2^64) * 2^64) * 2^64) lt1
  have h2 := laneOf_add_mul d2 (d3 + (d4 + d5 * 2^64) * 2^64) lt2
  have h3 := laneOf_add_mul d3 (d4 + d5 * 2^64) lt3
  have h4 := laneOf_add_mul d4 d5 lt4
  have hdiv_step : ∀ x k : Nat, x / 2^(64 * (k + 1)) = (x / 2^(64 * k)) / 2^64 := fun x k => by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; ring_nf
  have q0 : (a - b) / 2^(64 * 0) = a - b := by simp
  have q1 : (a - b) / 2^(64 * 1) = d1 + (d2 + (d3 + (d4 + d5 * 2^64) * 2^64) * 2^64) * 2^64 := by
    rw [hdiv_step, q0, hD]; exact h0.2
  have q2 : (a - b) / 2^(64 * 2) = d2 + (d3 + (d4 + d5 * 2^64) * 2^64) * 2^64 := by
    rw [hdiv_step, q1]; exact h1.2
  have q3 : (a - b) / 2^(64 * 3) = d3 + (d4 + d5 * 2^64) * 2^64 := by
    rw [hdiv_step, q2]; exact h2.2
  have q4 : (a - b) / 2^(64 * 4) = d4 + d5 * 2^64 := by
    rw [hdiv_step, q3]; exact h3.2
  have q5 : (a - b) / 2^(64 * 5) = d5 := by
    rw [hdiv_step, q4]; exact h4.2
  intro k hk
  rw [show laneOf (a - b) k = ((a - b) / 2^(64 * k)) % 2^64 by rw [laneOf, Nat.shiftRight_eq_div_pow]]
  interval_cases k
  · rw [q0, hD]; exact h0.1
  · rw [q1]; exact h1.1
  · rw [q2]; exact h2.1
  · rw [q3]; exact h3.1
  · rw [q4]; exact h4.1
  · rw [q5]; exact Nat.mod_eq_of_lt lt5

lemma laneOf_laneL : ∀ k < 6, laneOf laneL k = 2^60 := by decide
lemma laneOf_laneO : ∀ k < 6, laneOf laneO k = 1 := by decide
lemma laneL_lt : laneL < B384 := by decide
lemma laneO_lt : laneO < B384 := by decide

lemma lane_testBit {w k b : Nat} (hb : b < 64) :
    (laneOf w k).testBit b = w.testBit (64 * k + b) := by
  simp only [laneOf, Nat.testBit_mod_two_pow, hb, decide_true, Bool.true_and, Nat.testBit_shiftRight]

lemma swar_empty {w : Nat} (hw : w < B384) (hbound : ∀ k < 6, laneOf w k < 2^60)
    (hne : ((laneL - w) &&& laneL) ≠ 0) :
    ∃ k < 6, laneOf w k = 0 := by
  by_contra hall
  push Not at hall
  have hle : ∀ k < 6, laneOf w k ≤ laneOf laneL k := fun k hk => by
    rw [laneOf_laneL k hk]; exact Nat.le_of_lt (hbound k hk)
  have hzero : (laneL - w) &&& laneL = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_land, Nat.zero_testBit]
    by_cases hj : laneL.testBit j = true
    · have hj_lt : j < 384 := by
        by_contra hge
        have hL2 : laneL < Nat.pow 2 384 := B384_eq ▸ laneL_lt
        have := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hL2 (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
        simp [this] at hj
      have hk : j / 64 < 6 := by omega
      have hb : j % 64 < 64 := Nat.mod_lt _ (by omega)
      have hj_eq : 64 * (j / 64) + j % 64 = j := Nat.div_add_mod j 64
      have hLbit : (laneOf laneL (j / 64)).testBit (j % 64) = true := by
        rw [lane_testBit hb, hj_eq]; exact hj
      rw [laneOf_laneL _ hk, Nat.testBit_two_pow, decide_eq_true_eq] at hLbit
      have hsub := lane_sub_eq laneL_lt hw hle (j / 64) hk
      rw [laneOf_laneL _ hk] at hsub
      have hpos : 0 < laneOf w (j / 64) := Nat.pos_of_ne_zero (hall _ hk)
      have hlt60 : laneOf (laneL - w) (j / 64) < 2^60 := by omega
      have hbf : (laneL - w).testBit j = false := by
        rw [← hj_eq, ← lane_testBit hb, ← hLbit]
        exact Nat.testBit_eq_false_of_lt hlt60
      simp [hbf]
    · simp [Bool.eq_false_iff.mpr hj]
  exact hne hzero

lemma shiftOf_spec {u : Nat} (hu : u ≠ 0) (hsub : ∀ j, u.testBit j = true → ∃ k < 6, j = 64 * k + 60) :
    ∃ k < 6, shiftOf u = 64 * k ∧ u.testBit (64 * k + 60) = true := by
  have hex : ∃ j, u.testBit j = true := by
    by_contra h; push Not at h
    exact hu (Nat.eq_of_testBit_eq fun j => by simp [Bool.eq_false_iff.mpr (h j)])
  obtain ⟨j, hj⟩ := hex
  obtain ⟨k0, hk0, rfl⟩ := hsub j hj
  have hm192 : ∀ b, ((1 <<< 192) - 1).testBit b = decide (b < 192) := fun b => by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  have h192 : (u &&& ((1 <<< 192) - 1)) ≠ 0 ↔ u.testBit 60 = true ∨ u.testBit 124 = true ∨ u.testBit 188 = true := by
    constructor
    · intro hne
      by_contra hno; push Not at hno
      apply hne; apply Nat.eq_of_testBit_eq; intro b
      rw [Nat.testBit_land, Nat.zero_testBit, hm192]
      by_cases hb : u.testBit b = true
      · obtain ⟨k, hk, rfl⟩ := hsub b hb
        have hge : k ≥ 3 := by by_contra hlt; interval_cases k <;> simp_all
        have hf : decide (64 * k + 60 < 192) = false := decide_eq_false (by omega)
        rw [hb, hf]; rfl
      · rw [Bool.eq_false_iff.mpr hb]; rfl
    · rintro (h | h | h) h0
      · have := congrArg (fun x => x.testBit 60) h0
        rw [Nat.testBit_land, hm192, h] at this; simp at this
      · have := congrArg (fun x => x.testBit 124) h0
        rw [Nat.testBit_land, hm192, h] at this; simp at this
      · have := congrArg (fun x => x.testBit 188) h0
        rw [Nat.testBit_land, hm192, h] at this; simp at this
  have hbit : ∀ b : Nat, (u &&& (1 <<< b) != 0) = u.testBit b := fun b => by
    rw [Nat.shiftLeft_eq, one_mul]
    cases hb : u.testBit b
    · have h0 : u &&& 2^b = 0 := by
        apply Nat.eq_of_testBit_eq; intro x
        rw [Nat.testBit_land, Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases hbx : b = x
        · subst hbx; simp [hb]
        · simp [hbx]
      simp [h0]
    · have hne : u &&& 2^b ≠ 0 := fun h0 => by
        have := congrArg (fun x => x.testBit b) h0
        rw [Nat.testBit_land, Nat.testBit_two_pow, hb] at this; simp at this
      simp [hne]
  unfold shiftOf
  by_cases hlow : (u &&& ((1 <<< 192) - 1) != 0) = true
  · rw [if_pos hlow]
    have hlow' : u &&& ((1 <<< 192) - 1) ≠ 0 := by simpa using hlow
    rcases h192.mp hlow' with h0 | h1 | h2
    · rw [hbit, h0]; exact ⟨0, by omega, rfl, h0⟩
    · by_cases h0 : u.testBit 60 = true
      · rw [hbit, h0]; exact ⟨0, by omega, rfl, h0⟩
      · rw [hbit, Bool.eq_false_iff.mpr h0, if_neg (by decide), hbit, h1]
        exact ⟨1, by omega, rfl, h1⟩
    · by_cases h0 : u.testBit 60 = true
      · rw [hbit, h0]; exact ⟨0, by omega, rfl, h0⟩
      · by_cases h1 : u.testBit 124 = true
        · rw [hbit, Bool.eq_false_iff.mpr h0, if_neg (by decide), hbit, h1]
          exact ⟨1, by omega, rfl, h1⟩
        · rw [hbit, Bool.eq_false_iff.mpr h0, if_neg (by decide), hbit, Bool.eq_false_iff.mpr h1, if_neg (by decide)]
          exact ⟨2, by omega, rfl, h2⟩
  · rw [if_neg hlow]
    have hlow0 : u &&& ((1 <<< 192) - 1) = 0 := by simpa using hlow
    have hge3 : k0 ≥ 3 := by
      by_contra hlt
      apply h192.mpr _ hlow0
      interval_cases k0 <;> simp [hj]
    have h345 : u.testBit 252 = true ∨ u.testBit 316 = true ∨ u.testBit 380 = true := by
      interval_cases k0 <;> simp [hj]
    rcases h345 with h3 | h4 | h5
    · rw [hbit, h3]; exact ⟨3, by omega, rfl, h3⟩
    · by_cases h3 : u.testBit 252 = true
      · rw [hbit, h3]; exact ⟨3, by omega, rfl, h3⟩
      · rw [hbit, Bool.eq_false_iff.mpr h3, if_neg (by decide), hbit, h4]
        exact ⟨4, by omega, rfl, h4⟩
    · by_cases h3 : u.testBit 252 = true
      · rw [hbit, h3]; exact ⟨3, by omega, rfl, h3⟩
      · by_cases h4 : u.testBit 316 = true
        · rw [hbit, Bool.eq_false_iff.mpr h3, if_neg (by decide), hbit, h4]
          exact ⟨4, by omega, rfl, h4⟩
        · rw [hbit, Bool.eq_false_iff.mpr h3, if_neg (by decide), hbit, Bool.eq_false_iff.mpr h4, if_neg (by decide)]
          exact ⟨5, by omega, rfl, h5⟩

lemma testBit_eq_two_pow_of_thin {x p : Nat} (hp : x.testBit p = true)
    (hhi : ∀ j, p < j → x.testBit j = false) (hthin : x &&& (x - 1) = 0) :
    x = 2^p := by
  have hlt : x < 2^(p + 1) := by
    by_contra hge
    have hdiv : x / 2^(p + 1) ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.not_lt.mp hge) (Nat.two_pow_pos _))
    have hex : ∃ m, (x / 2^(p + 1)).testBit m = true := by
      by_contra hno; push Not at hno
      exact hdiv (Nat.eq_of_testBit_eq fun m => by simp [Bool.eq_false_iff.mpr (hno m)])
    obtain ⟨m, hm⟩ := hex
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight] at hm
    have := hhi (p + 1 + m) (by omega)
    simp [this] at hm
  have hge : 2^p ≤ x := by
    by_contra hltp
    have := Nat.testBit_eq_false_of_lt (Nat.lt_of_not_ge hltp)
    simp [this] at hp
  by_contra hne
  have hgt : 2^p < x := Nat.lt_of_le_of_ne hge (Ne.symm hne)
  have hq : (x - 1) / 2^p = 1 := by
    have h1 : 1 * 2^p ≤ x - 1 := by omega
    have h2 : x - 1 < 2 * 2^p := by rw [Nat.pow_succ, mul_comm] at hlt; omega
    exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos p)).mpr h2))
      ((Nat.le_div_iff_mul_le (Nat.two_pow_pos p)).mpr h1)
  have hsub1 : (x - 1).testBit p = true := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hq]; rfl
  have hbad := congrArg (fun y => y.testBit p) hthin
  rw [Nat.testBit_land, hp, hsub1] at hbad; simp at hbad

lemma swar_unit {w : Nat} (hw : w < B384)
    (hpos : ∀ k < 6, 0 < laneOf w k) (hbound : ∀ k < 6, laneOf w k < 2^60)
    (hne : ((laneL - (w &&& (w - laneO))) &&& laneL) ≠ 0) :
    let u := (laneL - (w &&& (w - laneO))) &&& laneL
    let shift := shiftOf u
    ∃ k < 6, shift = 64 * k ∧
      ∀ b < 60, (laneOf w k).testBit b = true → b = piv6 ((w >>> shift) &&& mask60) := by
  set w' := w &&& (w - laneO)
  set u := (laneL - w') &&& laneL
  have hleO : ∀ k < 6, laneOf laneO k ≤ laneOf w k := fun k hk => by
    rw [laneOf_laneO k hk]; exact hpos k hk
  have hwO : ∀ k < 6, laneOf (w - laneO) k = laneOf w k - 1 := fun k hk => by
    rw [lane_sub_eq hw laneO_lt hleO k hk, laneOf_laneO k hk]
  have hw'_lt : w' < B384 := lt_of_le_of_lt Nat.and_le_left hw
  have hw'_lane : ∀ k < 6, laneOf w' k = laneOf w k &&& (laneOf w k - 1) := fun k hk => by
    apply Nat.eq_of_testBit_eq; intro b
    by_cases hb : b < 64
    · rw [lane_testBit hb, Nat.testBit_land, Nat.testBit_land, ← lane_testBit hb, ← lane_testBit hb, hwO k hk]
    · have h1 : laneOf w' k < 2^64 := Nat.mod_lt _ (by norm_num)
      have h2 : laneOf w k &&& (laneOf w k - 1) < 2^64 := lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (by norm_num))
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hb))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hb)))]
  have hw'_bound : ∀ k < 6, laneOf w' k < 2^60 := fun k hk => by
    rw [hw'_lane k hk]; exact lt_of_le_of_lt Nat.and_le_left (hbound k hk)
  have hleL : ∀ k < 6, laneOf w' k ≤ laneOf laneL k := fun k hk => by
    rw [laneOf_laneL k hk]; exact Nat.le_of_lt (hw'_bound k hk)
  have hu_sub : ∀ j, u.testBit j = true → ∃ k < 6, j = 64 * k + 60 := fun j hj => by
    rw [Nat.testBit_land, Bool.and_eq_true] at hj
    have hL := hj.2
    have hj_lt : j < 384 := by
      by_contra hge
      have hL2 : laneL < Nat.pow 2 384 := B384_eq ▸ laneL_lt
      have := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hL2 (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
      simp [this] at hL
    have hk : j / 64 < 6 := by omega
    have hb : j % 64 < 64 := Nat.mod_lt _ (by omega)
    have hj_eq : 64 * (j / 64) + j % 64 = j := Nat.div_add_mod j 64
    have hLb : (laneOf laneL (j / 64)).testBit (j % 64) = true := by rw [lane_testBit hb, hj_eq]; exact hL
    rw [laneOf_laneL _ hk, Nat.testBit_two_pow, decide_eq_true_eq] at hLb
    exact ⟨j / 64, hk, by omega⟩
  obtain ⟨k, hk, hshift, hubit⟩ := shiftOf_spec hne hu_sub
  refine ⟨k, hk, hshift, ?_⟩
  rw [Nat.testBit_land, Bool.and_eq_true] at hubit
  have hsub := lane_sub_eq laneL_lt hw'_lt hleL k hk
  rw [laneOf_laneL k hk] at hsub
  have hw'k0 : laneOf w' k = 0 := by
    by_contra hne0
    have hlt60 : laneOf (laneL - w') k < 2^60 := by omega
    have := Nat.testBit_eq_false_of_lt hlt60
    rw [lane_testBit (by omega)] at this
    simp [this] at hubit
  rw [hw'_lane k hk] at hw'k0
  have hslice : (w >>> (64 * k)) &&& mask60 = laneOf w k := by
    have hlt60 : laneOf w k < 2^60 := hbound k hk
    apply Nat.eq_of_testBit_eq; intro b
    rw [Nat.testBit_land, Nat.testBit_shiftRight]
    by_cases hb : b < 60
    · have hm : mask60.testBit b = true := by
        unfold mask60; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hb
      rw [hm, Bool.and_true, lane_testBit (by omega)]
    · have hm : mask60.testBit b = false := by
        unfold mask60; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_false hb
      rw [hm, Bool.and_false, Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt60 (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hb)))]
  rw [hshift, hslice]
  have hp := piv6_spec (Nat.ne_of_gt (hpos k hk)) (lt_trans (hbound k hk) (by norm_num))
  have heq2p := testBit_eq_two_pow_of_thin hp.2.1 hp.2.2 hw'k0
  intro b _ hbit
  rw [heq2p, Nat.testBit_two_pow, decide_eq_true_eq] at hbit
  exact hbit.symm

-- ============================================================
-- 4. Table & Bitmask Specifications (Module A)
-- ============================================================

lemma testBit_packDC (w : Nat) (hw : 0 < w) :
    ∀ fuel xs, xs.length ≤ 2^fuel → (∀ x ∈ xs, x < 2^w) →
      ∀ k, (packDC w (fuel + 1) xs).testBit k =
        if k / w < xs.length then (xs.getD (k / w) 0).testBit (k % w) else false := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs hlen hlt k
    rcases xs with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · simp [packDC]
    · simp only [packDC, List.length_singleton]
      by_cases hk : k < w
      · have hdiv : k / w = 0 := Nat.div_eq_of_lt hk
        have hmod : k % w = k := Nat.mod_eq_of_lt hk
        simp [hdiv, hmod]
      · have hge : 1 ≤ k / w := Nat.div_pos (Nat.not_lt.mp hk) hw
        have hx : x < 2^w := hlt x (by simp)
        have hfalse : x.testBit k = false :=
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hk)))
        have hnot : ¬ (k / w < 1) := by omega
        simp [hnot, hfalse]
    · simp at hlen
  | succ f ih =>
    intro xs hlen hlt k
    match xs with
    | [] => simp [packDC]
    | [x] =>
      simp only [packDC, List.length_singleton]
      by_cases hk : k < w
      · have hdiv : k / w = 0 := Nat.div_eq_of_lt hk
        have hmod : k % w = k := Nat.mod_eq_of_lt hk
        simp [hdiv, hmod]
      · have hge : 1 ≤ k / w := Nat.div_pos (Nat.not_lt.mp hk) hw
        have hx : x < 2^w := hlt x (by simp)
        have hfalse : x.testBit k = false :=
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hk)))
        have hnot : ¬ (k / w < 1) := by omega
        simp [hnot, hfalse]
    | x :: y :: rest =>
      set L := x :: y :: rest
      have hLlen : L.length = rest.length + 2 := rfl
      set n := L.length / 2
      have hn_le : n ≤ L.length := Nat.div_le_self _ _
      have htake_len : (L.take n).length = n := List.length_take_of_le hn_le
      have hdrop_len : (L.drop n).length = L.length - n := List.length_drop
      have htake_pow : (L.take n).length ≤ 2^f := by rw [htake_len]; rw [Nat.pow_succ] at hlen; omega
      have hdrop_pow : (L.drop n).length ≤ 2^f := by rw [hdrop_len]; rw [Nat.pow_succ] at hlen; omega
      have htake_lt : ∀ z ∈ L.take n, z < 2^w := fun z hz => hlt z (List.mem_of_mem_take hz)
      have hdrop_lt : ∀ z ∈ L.drop n, z < 2^w := fun z hz => hlt z (List.mem_of_mem_drop hz)
      have h1 := ih (L.take n) htake_pow htake_lt k
      change (packDC w (f + 1) (L.take n) ||| (packDC w (f + 1) (L.drop n) <<< (w * n))).testBit k = _
      rw [Nat.testBit_lor, Nat.testBit_shiftLeft, h1, htake_len]
      by_cases hk : k < w * n
      · have hdiv : k / w < n := (Nat.div_lt_iff_lt_mul hw).mpr (by simpa [mul_comm] using hk)
        have hge : ¬ (w * n ≤ k) := by omega
        simp only [hge, decide_false, Bool.false_and, Bool.or_false, hdiv, ↓reduceIte, lt_of_lt_of_le hdiv hn_le]
        congr 1
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hdiv]
      · have hge : w * n ≤ k := Nat.not_lt.mp hk
        have hdiv : ¬ (k / w < n) := by
          intro h; have := (Nat.div_lt_iff_lt_mul hw).mp h; rw [mul_comm] at this; omega
        have h2 := ih (L.drop n) hdrop_pow hdrop_lt (k - w * n)
        rw [hdrop_len] at h2
        have hsub_div : (k - w * n) / w = k / w - n := by
          have hk' : k = (k - w * n) + n * w := by rw [Nat.mul_comm n w]; omega
          conv_rhs => rw [hk', Nat.add_mul_div_right _ _ hw]
          exact (Nat.add_sub_cancel _ _).symm
        have hsub_mod : (k - w * n) % w = k % w := by
          have hk' : k = (k - w * n) + n * w := by rw [Nat.mul_comm n w]; omega
          conv_rhs => rw [hk', Nat.add_mul_mod_self_right]
        simp only [hdiv, ↓reduceIte, Bool.false_or, hge, decide_true, Bool.true_and, h2, hsub_div, hsub_mod]
        have hlt_iff : k / w - n < L.length - n ↔ k / w < L.length := by omega
        by_cases hlt' : k / w < L.length
        · have hlt'' : k / w - n < L.length - n := hlt_iff.mpr hlt'
          simp only [hlt'', hlt', ↓reduceIte]
          congr 1
          simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
          have : n + (k / w - n) = k / w := by omega
          rw [this]
        · have hlt'' : ¬ (k / w - n < L.length - n) := fun h => hlt' (hlt_iff.mp h)
          simp only [hlt'', hlt', ↓reduceIte]

lemma testBit_packDC_shift {w fuel : Nat} {xs : List Nat} (hw : 0 < w)
    (hlen : xs.length ≤ 2^fuel) (hlt : ∀ x ∈ xs, x < 2^w) {i j : Nat}
    (hi : i < xs.length) (hj : j < w) :
    ((packDC w (fuel + 1) xs) >>> (w * i)).testBit j = (xs.getD i 0).testBit j := by
  rw [Nat.testBit_shiftRight, testBit_packDC w hw fuel xs hlen hlt]
  have hdiv : (w * i + j) / w = i := by
    rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hj, add_zero]
  have hmod : (w * i + j) % w = j := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  rw [hdiv, hmod, if_pos hi]

lemma packDC_getD_mask {w fuel : Nat} {xs : List Nat} (hw : 0 < w)
    (hlen : xs.length ≤ 2^fuel) (hlt : ∀ x ∈ xs, x < 2^w) {i : Nat} (hi : i < xs.length) :
    ((packDC w (fuel + 1) xs) >>> (w * i)) &&& ((1 <<< w) - 1) = xs.getD i 0 := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_land, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < w
  · rw [decide_eq_true hj, Bool.and_true, testBit_packDC_shift hw hlen hlt hi hj]
  · rw [decide_eq_false hj, Bool.and_false]
    have hx : xs.getD i 0 < 2^w := by
      have : xs.getD i 0 = xs[i] := by simp [List.getD_eq_getElem?_getD, hi]
      rw [this]; exact hlt _ (List.getElem_mem hi)
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hj)))).symm

lemma countP_xor_bit {x i : Nat} (hi : i < 60) (hbit : x.testBit i = true) :
    (List.range 60).countP (fun b => (x ^^^ (1 <<< i)).testBit b) + 1 =
      (List.range 60).countP (fun b => x.testBit b) := by
  have hsub : ∀ l : List Nat, l.Nodup →
      (∀ b, b ∈ l → b = i → x.testBit b = true) →
      l.countP (fun b => (x ^^^ (1 <<< i)).testBit b) + (if i ∈ l then 1 else 0) =
      l.countP (fun b => x.testBit b) := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a as ih =>
      intro hnd _
      rcases List.nodup_cons.mp hnd with ⟨ha, hnd'⟩
      have ih' := ih hnd' (fun b _ hb => by rw [hb]; exact hbit)
      by_cases hai : a = i
      · subst hai
        have hxor : (x ^^^ (1 <<< a)).testBit a = false := by
          rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true rfl, hbit]; rfl
        have hnotin : ¬ (a ∈ as) := ha
        simp only [List.countP_cons, hxor, hbit, List.mem_cons, true_or, ↓reduceIte, hnotin, add_zero, Bool.false_eq_true] at ih' ⊢
        omega
      · have hxor : (x ^^^ (1 <<< i)).testBit a = x.testBit a := by
          rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
              decide_eq_false (Ne.symm hai), Bool.xor_false]
        have hmem : (i ∈ a :: as) ↔ (i ∈ as) := by simp [Ne.symm hai]
        simp only [List.countP_cons, hxor, hmem]
        omega
  have h := hsub (List.range 60) List.nodup_range (fun b _ hb => by rw [hb]; exact hbit)
  have hmem : i ∈ List.range 60 := List.mem_range.mpr hi
  simpa [hmem] using h

lemma lt_two_pow_of_testBit {x n : Nat} (h : ∀ j, n ≤ j → x.testBit j = false) :
    x < Nat.pow 2 n := by
  by_contra hge
  have hdiv : x / 2^n ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.not_lt.mp hge) (Nat.two_pow_pos n))
  have hex : ∃ m, (x / 2^n).testBit m = true := by
    by_contra hno; push Not at hno
    exact hdiv (Nat.eq_of_testBit_eq fun m => by rw [Nat.zero_testBit]; exact Bool.eq_false_iff.mpr (hno m))
  obtain ⟨m, hm⟩ := hex
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight] at hm
  simp [h (n + m) (by omega)] at hm

lemma bitsOf60_spec : ∀ k x acc, x < 2^60 →
    (List.range 60).countP (fun b => x.testBit b) ≤ k →
    (∀ b ∈ acc, x.testBit b = false) → acc.Nodup →
    (bitsOf60 k x acc).Nodup ∧ ∀ b, b ∈ bitsOf60 k x acc ↔ b ∈ acc ∨ x.testBit b = true := by
  intro k
  induction k with
  | zero =>
    intro x acc hx hcnt _ hnd
    have hx0 : x = 0 := by
      apply Nat.eq_of_testBit_eq; intro b
      simp only [Nat.zero_testBit]
      by_cases hb : b < 60
      · by_contra hne
        have hbt : x.testBit b = true := by cases h : x.testBit b <;> simp_all
        have hpos : 0 < (List.range 60).countP (fun j => x.testBit j) :=
          List.countP_pos_iff.mpr ⟨b, List.mem_range.mpr hb, hbt⟩
        omega
      · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hb)))
    subst hx0
    simp [bitsOf60, hnd]
  | succ k ih =>
    intro x acc hx hcnt hdisj hnd
    unfold bitsOf60
    by_cases hx0 : x = 0
    · subst hx0; simp [hnd]
    · simp only [beq_iff_eq, hx0, ↓reduceIte]
      set i := piv6 x
      have hp : i < 64 ∧ x.testBit i = true ∧ ∀ j, i < j → x.testBit j = false :=
        piv6_spec hx0 (lt_trans hx (by norm_num))
      have hi60 : i < 60 := by
        by_contra hge
        have h0 := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
        rw [hp.2.1] at h0; cases h0
      set x' := x ^^^ (1 <<< i)
      have hx'_lt : x' < 2^60 := lt_two_pow_of_testBit fun j hj => by
        rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
            decide_eq_false (by omega), Bool.xor_false]
        exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hj))
      have hcnt' : (List.range 60).countP (fun b => x'.testBit b) ≤ k := by
        have h1 := countP_xor_bit hi60 hp.2.1
        change (List.range 60).countP (fun b => x'.testBit b) + 1 = _ at h1
        omega
      have hdisj' : ∀ b ∈ i :: acc, x'.testBit b = false := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hba
        · rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true rfl, hp.2.1]; rfl
        · by_cases hbi : b = i
          · subst hbi; have h0 := hdisj i hba; rw [hp.2.1] at h0; cases h0
          · rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
                decide_eq_false (Ne.symm hbi), Bool.xor_false]
            exact hdisj b hba
      have hnd' : (i :: acc).Nodup :=
        List.nodup_cons.mpr ⟨(fun hi => by have h0 := hdisj i hi; rw [hp.2.1] at h0; cases h0), hnd⟩
      obtain ⟨hnd_res, hmem_res⟩ := ih x' (i :: acc) hx'_lt hcnt' hdisj' hnd'
      refine ⟨hnd_res, fun b => ?_⟩
      rw [hmem_res]
      by_cases hbi : b = i
      · subst hbi; simp only [List.mem_cons, true_or, hp.2.1, or_true]
      · have hxb : x'.testBit b = x.testBit b := by
          rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
              decide_eq_false (Ne.symm hbi), Bool.xor_false]
        simp [hbi, hxb]

lemma fiToLB_spec {fi : Nat} (hfi : fi < 344) :
    fiToLB fi < 384 ∧ fiToLB fi % 64 < 60 ∧ fiToLB fi / 64 < 6 ∧
    (fiToLB fi &&& 0x1c0) = 64 * (fiToLB fi / 64) := by
  have hand : ∀ q r : Nat, q < 6 → r < 60 → ((64 * q + r) &&& 0x1c0) = 64 * q := by
    intro q r hq hr
    apply Nat.eq_of_testBit_eq; intro b
    rw [Nat.testBit_land]
    by_cases hb : b < 6
    · have h0 : (0x1c0 : Nat).testBit b = false := by interval_cases b <;> rfl
      have h1 : (64 * q).testBit b = false := by
        have : 64 * q = q <<< 6 := by rw [Nat.shiftLeft_eq]; omega
        rw [this, Nat.testBit_shiftLeft, decide_eq_false (by omega)]; rfl
      rw [h0, Bool.and_false, h1]
    · by_cases hb9 : b < 9
      · have h0 : (0x1c0 : Nat).testBit b = true := by interval_cases b <;> rfl
        rw [h0, Bool.and_true]
        have hq' : ∀ x : Nat, x.testBit b = (x / 64).testBit (b - 6) := fun x => by
          rw [show (64 : Nat) = 2^6 by rfl, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]; congr 1; omega
        rw [hq' (64 * q + r), hq' (64 * q)]
        have hdiv1 : (64 * q + r) / 64 = q := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
        have hdiv2 : (64 * q) / 64 = q := by omega
        rw [hdiv1, hdiv2]
      · have h0 : (0x1c0 : Nat).testBit b = false :=
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by norm_num : 0x1c0 < 2^9) (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hb9)))
        have h1 : (64 * q).testBit b = false :=
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by omega : 64 * q < 2^9) (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hb9)))
        rw [h0, Bool.and_false, h1]
  unfold fiToLB
  split_ifs <;> refine ⟨by omega, by omega, by omega, ?_⟩
  · have hq : fi / 64 = 0 := Nat.div_eq_of_lt (by omega)
    rw [hq]; simpa using hand 0 fi (by omega) (by omega)
  · have := hand 1 (fi - 60) (by omega) (by omega); convert this using 2 <;> omega
  · have := hand 2 (fi - 120) (by omega) (by omega); convert this using 2 <;> omega
  · have := hand 3 (fi - 176) (by omega) (by omega); convert this using 2 <;> omega
  · have := hand 4 (fi - 232) (by omega) (by omega); convert this using 2 <;> omega
  · have := hand 5 (fi - 288) (by omega) (by omega); convert this using 2 <;> omega

lemma fiToLB_inj {fi fj : Nat} (h1 : fi < 344) (h2 : fj < 344) (heq : fiToLB fi = fiToLB fj) :
    fi = fj := by
  unfold fiToLB at heq; split_ifs at heq <;> omega

lemma testBit_toLaneMask_general (m b : Nat) :
    (toLaneMask m).testBit b =
      if b < 60 then m.testBit b
      else if 64 ≤ b ∧ b < 124 then m.testBit (b - 4)
      else if 128 ≤ b ∧ b < 184 then m.testBit (b - 8)
      else if 192 ≤ b ∧ b < 248 then m.testBit (b - 16)
      else if 256 ≤ b ∧ b < 312 then m.testBit (b - 24)
      else if 320 ≤ b ∧ b < 376 then m.testBit (b - 32)
      else false := by
  have hm60 : ∀ x, mask60.testBit x = decide (x < 60) := fun x => by
    unfold mask60; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  have hm56 : ∀ x, mask56.testBit x = decide (x < 56) := fun x => by
    unfold mask56; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  unfold toLaneMask
  simp only [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_land, Nat.testBit_shiftRight, hm60, hm56]
  by_cases h0 : b < 60
  · simp [h0, show ¬ (64 ≤ b) by omega, show ¬ (128 ≤ b) by omega, show ¬ (192 ≤ b) by omega,
          show ¬ (256 ≤ b) by omega, show ¬ (320 ≤ b) by omega]
  · by_cases h1 : 64 ≤ b ∧ b < 124
    · have hc : 60 + (b - 64) = b - 4 := by omega
      simp [h0, h1, show b - 64 < 60 by omega, show ¬ (128 ≤ b) by omega,
            show ¬ (192 ≤ b) by omega, show ¬ (256 ≤ b) by omega, show ¬ (320 ≤ b) by omega, hc]
    · by_cases h2 : 128 ≤ b ∧ b < 184
      · have hc : 120 + (b - 128) = b - 8 := by omega
        simp [h0, h1, h2, show ¬ (b - 64 < 60) by omega, show b - 128 < 56 by omega,
              show ¬ (192 ≤ b) by omega, show ¬ (256 ≤ b) by omega, show ¬ (320 ≤ b) by omega, hc]
      · by_cases h3 : 192 ≤ b ∧ b < 248
        · have hc : 176 + (b - 192) = b - 16 := by omega
          simp [h0, h1, h2, h3, show ¬ (b - 64 < 60) by omega, show ¬ (b - 128 < 56) by omega,
                show b - 192 < 56 by omega, show ¬ (256 ≤ b) by omega, show ¬ (320 ≤ b) by omega, hc]
        · by_cases h4 : 256 ≤ b ∧ b < 312
          · have hc : 232 + (b - 256) = b - 24 := by omega
            simp [h0, h1, h2, h3, h4, show ¬ (b - 64 < 60) by omega, show ¬ (b - 128 < 56) by omega,
                  show ¬ (b - 192 < 56) by omega, show b - 256 < 56 by omega, show ¬ (320 ≤ b) by omega, hc]
          · by_cases h5 : 320 ≤ b ∧ b < 376
            · have hc : 288 + (b - 320) = b - 32 := by omega
              simp [h0, h1, h2, h3, h4, h5, show ¬ (b - 64 < 60) by omega, show ¬ (b - 128 < 56) by omega,
                    show ¬ (b - 192 < 56) by omega, show ¬ (b - 256 < 56) by omega, show b - 320 < 56 by omega, hc]
            · simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte, decide_false, Bool.and_false, Bool.false_or]
              have c1 : ¬ (64 ≤ b ∧ b - 64 < 60) := by omega
              have c2 : ¬ (128 ≤ b ∧ b - 128 < 56) := by omega
              have c3 : ¬ (192 ≤ b ∧ b - 192 < 56) := by omega
              have c4 : ¬ (256 ≤ b ∧ b - 256 < 56) := by omega
              have c5 : ¬ (320 ≤ b ∧ b - 320 < 56) := by omega
              by_cases q1 : 64 ≤ b <;> by_cases q2 : 128 ≤ b <;> by_cases q3 : 192 ≤ b <;>
                by_cases q4 : 256 ≤ b <;> by_cases q5 : 320 ≤ b <;> simp_all

lemma toLaneMask_lt (m : Nat) :
    toLaneMask m < B384 ∧ ∀ k < 6, laneOf (toLaneMask m) k < 2^60 := by
  have hlt : toLaneMask m < Nat.pow 2 384 := lt_two_pow_of_testBit fun j hj => by
    rw [testBit_toLaneMask_general]
    have : ¬ (j < 60) ∧ ¬ (64 ≤ j ∧ j < 124) ∧ ¬ (128 ≤ j ∧ j < 184) ∧
      ¬ (192 ≤ j ∧ j < 248) ∧ ¬ (256 ≤ j ∧ j < 312) ∧ ¬ (320 ≤ j ∧ j < 376) := by omega
    simp [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2]
  refine ⟨B384_eq ▸ hlt, fun k hk => lt_two_pow_of_testBit fun j hj => ?_⟩
  by_cases hj64 : j < 64
  · rw [lane_testBit hj64, testBit_toLaneMask_general]
    interval_cases k <;> simp <;> split_ifs <;> omega
  · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hj64)))

lemma testBit_toLaneMask (m : Nat) {fi : Nat} (hfi : fi < 344) :
    (toLaneMask m).testBit (fiToLB fi) = m.testBit fi := by
  rw [testBit_toLaneMask_general]
  unfold fiToLB
  by_cases c0 : fi < 60
  · simp [c0]
  · by_cases c1 : fi < 120
    · simp only [c0, c1, ↓reduceIte, show ¬ (fi + 4 < 60) by omega,
        show 64 ≤ fi + 4 ∧ fi + 4 < 124 by omega, and_self, show fi + 4 - 4 = fi by omega]
    · by_cases c2 : fi < 176
      · simp only [c0, c1, c2, ↓reduceIte, show ¬ (fi + 8 < 60) by omega,
          show ¬ (64 ≤ fi + 8 ∧ fi + 8 < 124) by omega,
          show 128 ≤ fi + 8 ∧ fi + 8 < 184 by omega, and_self, show fi + 8 - 8 = fi by omega]
      · by_cases c3 : fi < 232
        · simp only [c0, c1, c2, c3, ↓reduceIte, show ¬ (fi + 16 < 60) by omega,
            show ¬ (64 ≤ fi + 16 ∧ fi + 16 < 124) by omega,
            show ¬ (128 ≤ fi + 16 ∧ fi + 16 < 184) by omega,
            show 192 ≤ fi + 16 ∧ fi + 16 < 248 by omega, and_self, show fi + 16 - 16 = fi by omega]
        · by_cases c4 : fi < 288
          · simp only [c0, c1, c2, c3, c4, ↓reduceIte, show ¬ (fi + 24 < 60) by omega,
              show ¬ (64 ≤ fi + 24 ∧ fi + 24 < 124) by omega,
              show ¬ (128 ≤ fi + 24 ∧ fi + 24 < 184) by omega,
              show ¬ (192 ≤ fi + 24 ∧ fi + 24 < 248) by omega,
              show 256 ≤ fi + 24 ∧ fi + 24 < 312 by omega, and_self, show fi + 24 - 24 = fi by omega]
          · simp only [c0, c1, c2, c3, c4, ↓reduceIte, show ¬ (fi + 32 < 60) by omega,
              show ¬ (64 ≤ fi + 32 ∧ fi + 32 < 124) by omega,
              show ¬ (128 ≤ fi + 32 ∧ fi + 32 < 184) by omega,
              show ¬ (192 ≤ fi + 32 ∧ fi + 32 < 248) by omega,
              show ¬ (256 ≤ fi + 32 ∧ fi + 32 < 312) by omega,
              show 320 ≤ fi + 32 ∧ fi + 32 < 376 by omega, and_self, show fi + 32 - 32 = fi by omega]

lemma full384_spec :
    full384 < B384 ∧ (∀ k < 6, laneOf full384 k < 2^60) ∧
    ∀ fi < 344, full384.testBit (fiToLB fi) = true := by
  have heq : full384 = toLaneMask mask344 := by decide
  rw [heq]
  refine ⟨(toLaneMask_lt mask344).1, (toLaneMask_lt mask344).2, fun fi hfi => ?_⟩
  rw [testBit_toLaneMask mask344 hfi]
  unfold mask344; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true hfi]

lemma getD_append_left {a b : List Nat} {i : Nat} (hi : i < a.length) :
    (a ++ b).getD i 0 = a.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_append_right {a b : List Nat} {i : Nat} (hi : a.length ≤ i) :
    (a ++ b).getD i 0 = b.getD (i - a.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

lemma getD_take_drop {xs : List Nat} {a b i : Nat} (hi : i < b) :
    ((xs.drop a).take b).getD i 0 = xs.getD (a + i) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, List.getElem?_drop]

lemma getD_pad_block {xs zs : List Nat} {a b i : Nat} (hlen : a + b ≤ xs.length) (hi : i < b) :
    ((xs.drop a).take b ++ zs).getD i 0 = xs.getD (a + i) 0 := by
  have h1 : ((xs.drop a).take b).length = b := by rw [List.length_take, List.length_drop]; omega
  rw [getD_append_left (h1.symm ▸ hi), getD_take_drop hi]

lemma pad384_spec {xs : List Nat} (hlen : xs.length = 344) :
    (pad384 xs).length = 384 ∧ ∀ fi < 344, (pad384 xs).getD (fiToLB fi) 0 = xs.getD fi 0 := by
  have aux : ∀ p0 p1 p2 p3 p4 p5 : List Nat,
      p0.length = 64 → p1.length = 64 → p2.length = 64 → p3.length = 64 → p4.length = 64 → p5.length = 64 →
      (∀ i < 60, p0.getD i 0 = xs.getD i 0) →
      (∀ i < 60, p1.getD i 0 = xs.getD (60 + i) 0) →
      (∀ i < 56, p2.getD i 0 = xs.getD (120 + i) 0) →
      (∀ i < 56, p3.getD i 0 = xs.getD (176 + i) 0) →
      (∀ i < 56, p4.getD i 0 = xs.getD (232 + i) 0) →
      (∀ i < 56, p5.getD i 0 = xs.getD (288 + i) 0) →
      (p0 ++ (p1 ++ (p2 ++ (p3 ++ (p4 ++ p5))))).length = 384 ∧
      ∀ fi < 344, (p0 ++ (p1 ++ (p2 ++ (p3 ++ (p4 ++ p5))))).getD (fiToLB fi) 0 = xs.getD fi 0 := by
    intro p0 p1 p2 p3 p4 p5 l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
    refine ⟨by simp [l0, l1, l2, l3, l4, l5], fun fi hfi => ?_⟩
    unfold fiToLB
    by_cases c0 : fi < 60
    · simp only [c0, ↓reduceIte]; rw [getD_append_left (by omega), h0 fi c0]
    · by_cases c1 : fi < 120
      · simp only [c0, c1, ↓reduceIte]
        rw [getD_append_right (by omega), l0, getD_append_left (by omega), h1 (fi + 4 - 64) (by omega)]
        exact congrArg (fun k => xs.getD k 0) (by omega)
      · by_cases c2 : fi < 176
        · simp only [c0, c1, c2, ↓reduceIte]
          rw [getD_append_right (by omega), l0, getD_append_right (by omega), l1,
              getD_append_left (by omega), h2 (fi + 8 - 64 - 64) (by omega)]
          exact congrArg (fun k => xs.getD k 0) (by omega)
        · by_cases c3 : fi < 232
          · simp only [c0, c1, c2, c3, ↓reduceIte]
            rw [getD_append_right (by omega), l0, getD_append_right (by omega), l1,
                getD_append_right (by omega), l2, getD_append_left (by omega), h3 (fi + 16 - 64 - 64 - 64) (by omega)]
            exact congrArg (fun k => xs.getD k 0) (by omega)
          · by_cases c4 : fi < 288
            · simp only [c0, c1, c2, c3, c4, ↓reduceIte]
              rw [getD_append_right (by omega), l0, getD_append_right (by omega), l1,
                  getD_append_right (by omega), l2, getD_append_right (by omega), l3,
                  getD_append_left (by omega), h4 (fi + 24 - 64 - 64 - 64 - 64) (by omega)]
              exact congrArg (fun k => xs.getD k 0) (by omega)
            · simp only [c0, c1, c2, c3, c4, ↓reduceIte]
              rw [getD_append_right (by omega), l0, getD_append_right (by omega), l1,
                  getD_append_right (by omega), l2, getD_append_right (by omega), l3,
                  getD_append_right (by omega), l4, h5 (fi + 32 - 64 - 64 - 64 - 64 - 64) (by omega)]
              exact congrArg (fun k => xs.getD k 0) (by omega)
  have hpad : pad384 xs = (xs.take 60 ++ [0,0,0,0]) ++ (((xs.drop 60).take 60 ++ [0,0,0,0]) ++
      (((xs.drop 120).take 56 ++ [0,0,0,0,0,0,0,0]) ++ (((xs.drop 176).take 56 ++ [0,0,0,0,0,0,0,0]) ++
      (((xs.drop 232).take 56 ++ [0,0,0,0,0,0,0,0]) ++ ((xs.drop 288).take 56 ++ [0,0,0,0,0,0,0,0]))))) := by
    simp [pad384, List.append_assoc]
  rw [hpad]
  exact aux _ _ _ _ _ _
    (by simp [hlen]) (by simp [hlen]) (by simp [hlen]) (by simp [hlen]) (by simp [hlen]) (by simp [hlen])
    (fun i hi => by have := getD_pad_block (xs := xs) (zs := [0,0,0,0]) (a := 0) (b := 60) (by omega) hi; simpa using this)
    (fun i hi => getD_pad_block (by omega) hi)
    (fun i hi => getD_pad_block (by omega) hi)
    (fun i hi => getD_pad_block (by omega) hi)
    (fun i hi => getD_pad_block (by omega) hi)
    (fun i hi => getD_pad_block (by omega) hi)

def strictInc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => a < b && strictInc (b :: t)

-- Fast structural facts on small K6 tables (< 1s in kernel!)
def checkSmallFacts : Bool :=
  allEdges.length == 15 &&
  allMatchings.length == 15 &&
  allLabels.length == 60 &&
  rhoLab.length == 60 &&
  a0Ordered.length == 36 &&
  v0EOrdered.length == 6 &&
  ofs0.length == 344 &&
  bl0.length == 60 &&
  (List.range 60).all (fun li => rhoLab.getD li 0 < 60 && rhoLab.getD (rhoLab.getD (rhoLab.getD li 0) 0) 0 == li) &&
  (List.range 36).all (fun pi => a0Ordered.getD pi 0 < 60 &&
    (List.range 36).all (fun pj => pi == pj || a0Ordered.getD pi 0 != a0Ordered.getD pj 0)) &&
  (List.range 344).all (fun fi =>
    let f := ofs0.getD fi 0
    f < (1 <<< 60) &&
    (List.range 60).countP (fun b => f.testBit b) == 6 &&
    (List.range 60).all (fun b => !f.testBit b || a0Ordered.contains b) &&
    (List.range 6).all (fun k => f.testBit (v0EOrdered.getD k 0) == (fiToLB fi / 64 == k))) &&
  ofs0Raw.all (fun f => ofs0.contains f) &&
  strictInc (insSort (· <= ·) ofs0)

theorem smallFacts_true : checkSmallFacts = true := by decide +kernel

-- ============================================================
-- 4b. Symbolic Table Specifications (Module A2)
-- ============================================================

lemma insBy_perm {α : Type} (le : α → α → Bool) (x : α) (xs : List α) :
    List.Perm (insBy le x xs) (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insBy
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

lemma insSort_perm {α : Type} (le : α → α → Bool) (xs : List α) :
    List.Perm (insSort le xs) xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (insBy_perm le x _).trans (List.Perm.cons x ih)

lemma strictInc_nodup : ∀ xs : List Nat, strictInc xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: t, h => by
    unfold strictInc at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    have hnd := strictInc_nodup (b :: t) h.2
    have hgt : ∀ z ∈ b :: t, a < z := by
      have aux : ∀ l : List Nat, strictInc l = true → ∀ y, (∀ h1 : l ≠ [], y < l.head h1) → ∀ z ∈ l, y < z := by
        intro l
        induction l with
        | nil => intro _ _ _ _ hz; cases hz
        | cons u us ih =>
          intro hinc y hy z hz
          rcases List.mem_cons.mp hz with rfl | hzus
          · exact hy (by simp)
          · cases us with
            | nil => cases hzus
            | cons v vs =>
              unfold strictInc at hinc; rw [Bool.and_eq_true, decide_eq_true_eq] at hinc
              exact ih hinc.2 y (fun _ => Nat.lt_trans (hy (by simp)) hinc.1) z hzus
      exact aux (b :: t) h.2 a (fun _ => h.1)
    exact List.nodup_cons.mpr ⟨fun ha => Nat.lt_irrefl a (hgt a ha), hnd⟩

lemma allEdges_len : allEdges.length = 15 := by
  have h := smallFacts_true; unfold checkSmallFacts at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1
lemma allMatchings_len : allMatchings.length = 15 := by
  have h := smallFacts_true; unfold checkSmallFacts at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.2
lemma allLabels_len : allLabels.length = 60 := by
  have h := smallFacts_true; unfold checkSmallFacts at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.2
lemma rhoLab_len : rhoLab.length = 60 := by
  have h := smallFacts_true; unfold checkSmallFacts at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.2
lemma a0Ordered_len : a0Ordered.length = 36 := by
  have h := smallFacts_true; unfold checkSmallFacts at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.2
lemma v0EOrdered_len : v0EOrdered.length = 6 := by
  have h := smallFacts_true; unfold checkSmallFacts at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.2
lemma ofs0_len : ofs0.length = 344 := by
  have h := smallFacts_true; unfold checkSmallFacts at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.2
lemma bl0_len : bl0.length = 60 := by
  have h := smallFacts_true; unfold checkSmallFacts at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.2
lemma rhoLab_props {li : Nat} (hli : li < 60) :
    rhoLab.getD li 0 < 60 ∧ rhoLab.getD (rhoLab.getD (rhoLab.getD li 0) 0) 0 = li := by
  have h := smallFacts_true; unfold checkSmallFacts at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at h
  exact h.1.1.1.1.2 li hli
lemma a0Ordered_props {pi : Nat} (hpi : pi < 36) :
    a0Ordered.getD pi 0 < 60 ∧ ∀ pj < 36, a0Ordered.getD pi 0 = a0Ordered.getD pj 0 → pi = pj := by
  have h := smallFacts_true; unfold checkSmallFacts at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at h
  have hp := h.1.1.1.2 pi hpi
  refine ⟨hp.1, fun pj hpj heq => ?_⟩
  have h2 := hp.2 pj hpj
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h2
  rcases h2 with rfl | hne
  · rfl
  · exact absurd heq hne
lemma ofs0_props {fi : Nat} (hfi : fi < 344) :
    ofs0.getD fi 0 < 2^60 ∧
    (List.range 60).countP (fun b => (ofs0.getD fi 0).testBit b) = 6 ∧
    (∀ b < 60, (ofs0.getD fi 0).testBit b = true → a0Ordered.contains b = true) ∧
    (∀ k < 6, (ofs0.getD fi 0).testBit (v0EOrdered.getD k 0) = (fiToLB fi / 64 == k)) := by
  have h := smallFacts_true; unfold checkSmallFacts at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at h
  have hf := h.1.1.2 fi hfi
  refine ⟨by simpa [Nat.shiftLeft_eq] using hf.1.1.1, hf.1.1.2, fun b hb hbit => ?_, hf.2⟩
  have h3 := hf.1.2 b hb
  simp only [Bool.or_eq_true, Bool.not_eq_true', hbit] at h3
  rcases h3 with hc | hc
  · cases hc
  · exact hc
lemma ofs0Raw_sub_ofs0 {f : Nat} (hf : f ∈ ofs0Raw) : f ∈ ofs0 := by
  have h := smallFacts_true; unfold checkSmallFacts at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq] at h
  have := h.1.2 f hf
  simpa [List.contains_iff_mem] using this
lemma ofs0_nodup : ofs0.Nodup := by
  have h := smallFacts_true; unfold checkSmallFacts at h
  simp only [Bool.and_eq_true] at h
  exact (insSort_perm _ ofs0).nodup_iff.mp (strictInc_nodup _ h.2)
lemma ofs0_inj {fi fj : Nat} (h1 : fi < 344) (h2 : fj < 344) (heq : ofs0.getD fi 0 = ofs0.getD fj 0) :
    fi = fj := by
  have hlen := ofs0_len
  have e1 : ofs0.getD fi 0 = ofs0[fi]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have e2 : ofs0.getD fj 0 = ofs0[fj]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  rw [e1, e2] at heq
  exact (List.Nodup.getElem_inj_iff ofs0_nodup).mp heq

lemma getD_map_of_lt {α β : Type} (f : α → β) (l : List α) (d : α) (d' : β) {i : Nat} (hi : i < l.length) :
    (l.map f).getD i d' = f (l.getD i d) := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getD_eq_getElem _ _ hi]

lemma mem_iff_getD {xs : List Nat} {x : Nat} : x ∈ xs ↔ ∃ i < xs.length, xs.getD i 0 = x := by
  constructor
  · intro h; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
    exact ⟨i, hi, List.getD_eq_getElem xs 0 hi⟩
  · rintro ⟨i, hi, rfl⟩; rw [List.getD_eq_getElem xs 0 hi]; exact List.getElem_mem hi

lemma foldl_or_bit {α : Type} (xs : List (α × Nat)) (p : α → Bool) (init j : Nat) :
    (xs.foldl (fun acc x => if p x.1 then acc ||| (1 <<< x.2) else acc) init).testBit j =
      (init.testBit j || xs.any (fun x => p x.1 && decide (x.2 = j))) := by
  induction xs generalizing init with
  | nil => simp
  | cons x as ih =>
    simp only [List.foldl_cons, List.any_cons, ih]
    by_cases hp : p x.1 = true
    · simp only [hp, ↓reduceIte, Bool.true_and, Nat.testBit_lor, Nat.shiftLeft_eq, one_mul,
        Nat.testBit_two_pow, Bool.or_assoc]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_or]

lemma foldl_or_mask {α : Type} (xs : List α) (g : α → Nat) (init j : Nat) :
    (xs.foldl (fun acc x => acc ||| g x) init).testBit j =
      (init.testBit j || xs.any (fun x => (g x).testBit j)) := by
  induction xs generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.any_cons, ih, Nat.testBit_lor, Bool.or_assoc]

lemma foldl_and_mask {α : Type} (xs : List α) (g : α → Nat) (init j : Nat) :
    (xs.foldl (fun acc x => acc &&& g x) init).testBit j =
      (init.testBit j && xs.all (fun x => (g x).testBit j)) := by
  induction xs generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.all_cons, ih, Nat.testBit_land, Bool.and_assoc]

lemma foldl_seen_bad {α : Type} (xs : List α) (hnd : xs.Nodup) (g : α → Nat) (j : Nat) :
    ((xs.foldl (fun (seen, bad) x => let b := g x; (seen ||| b, bad ||| (seen &&& b))) (0, 0)).2.testBit j = true) ↔
      ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y ∧ (g x).testBit j = true ∧ (g y).testBit j = true := by
  have aux : ∀ l : List α, l.Nodup → ∀ seen bad : Nat,
      let r := l.foldl (fun (s, bd) x => let b := g x; (s ||| b, bd ||| (s &&& b))) (seen, bad)
      (r.1.testBit j = (seen.testBit j || l.any (fun x => (g x).testBit j))) ∧
      (r.2.testBit j = true ↔ bad.testBit j = true ∨
        (seen.testBit j = true ∧ ∃ x ∈ l, (g x).testBit j = true) ∨
        ∃ x ∈ l, ∃ y ∈ l, x ≠ y ∧ (g x).testBit j = true ∧ (g y).testBit j = true) := by
    intro l
    induction l with
    | nil => intro _ seen bad; simp
    | cons a as ih =>
      intro hnd' seen bad
      rcases List.nodup_cons.mp hnd' with ⟨ha, hnda⟩
      have hrec := ih hnda (seen ||| g a) (bad ||| (seen &&& g a))
      dsimp only at hrec ⊢
      rw [List.foldl_cons]
      refine ⟨by rw [hrec.1]; simp [Bool.or_assoc], ?_⟩
      rw [hrec.2]
      simp only [Nat.testBit_lor, Nat.testBit_land, Bool.or_eq_true, Bool.and_eq_true]
      constructor
      · rintro ((hbd | ⟨hs, hga⟩) | ⟨hs | hga, x, hx, hgx⟩ | ⟨x, hx, y, hy, hne, hgx, hgy⟩)
        · exact Or.inl hbd
        · exact Or.inr (Or.inl ⟨hs, a, List.mem_cons_self .., hga⟩)
        · exact Or.inr (Or.inl ⟨hs, x, List.mem_cons_of_mem _ hx, hgx⟩)
        · exact Or.inr (Or.inr ⟨a, List.mem_cons_self .., x, List.mem_cons_of_mem _ hx,
            fun h => ha (h ▸ hx), hga, hgx⟩)
        · exact Or.inr (Or.inr ⟨x, List.mem_cons_of_mem _ hx, y, List.mem_cons_of_mem _ hy, hne, hgx, hgy⟩)
      · rintro (hbd | ⟨hs, x, hx, hgx⟩ | ⟨x, hx, y, hy, hne, hgx, hgy⟩)
        · exact Or.inl (Or.inl hbd)
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact Or.inl (Or.inr ⟨hs, hgx⟩)
          · exact Or.inr (Or.inl ⟨Or.inl hs, x, hx', hgx⟩)
        · rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hne
          · exact Or.inr (Or.inl ⟨Or.inr hgx, y, hy', hgy⟩)
          · exact Or.inr (Or.inl ⟨Or.inr hgy, x, hx', hgx⟩)
          · exact Or.inr (Or.inr ⟨x, hx', y, hy', hne, hgx, hgy⟩)
  have h := (aux xs hnd 0 0).2
  simpa using h

lemma testBit_bl0 {li fj : Nat} (hli : li < 60) :
    (bl0.getD li 0).testBit fj =
      if a0Ordered.contains li && decide (fj < 344) then (ofs0.getD fj 0).testBit li else false := by
  unfold bl0
  have hlen := ofs0_len
  rw [getD_map_of_lt _ _ 0 0 (by simp [hli])]
  have hr : (List.range 60).getD li 0 = li := by
    rw [List.getD_eq_getElem _ _ (by simp [hli]), List.getElem_range]
  rw [hr]
  by_cases ha : a0Ordered.contains li = true
  · simp only [ha, ↓reduceIte, Bool.true_and]
    change (ofs0.zipIdx.foldl (fun acc (x : Nat × Nat) => if x.1.testBit li then acc ||| (1 <<< x.2) else acc) 0).testBit fj = _
    rw [foldl_or_bit (p := fun f : Nat => f.testBit li)]
    simp only [Nat.zero_testBit, Bool.false_or]
    by_cases hfj : fj < 344
    · simp only [hfj, decide_true]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨f, k⟩, hmem, hbit, rfl⟩
        rcases List.mem_zipIdx hmem with ⟨_, hk, hval⟩
        simp only [Nat.zero_add, Nat.sub_zero] at hk hval
        rw [List.getD_eq_getElem _ _ hk, ← hval]; simp [hbit]
      · intro hbit
        refine ⟨(ofs0[fj]'(by omega), fj), ?_, ?_, rfl⟩
        · have : (ofs0.zipIdx)[fj]'(by simp [hlen, hfj]) = (ofs0[fj]'(by omega), fj) := by simp
          rw [← this]; exact List.getElem_mem _
        · rw [List.getD_eq_getElem ofs0 0 (by omega)] at hbit; exact hbit
    · simp only [hfj, decide_false]
      apply Bool.eq_false_iff.mpr
      intro h
      rw [List.any_eq_true] at h
      obtain ⟨⟨f, k⟩, hmem, hcond⟩ := h
      rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases List.mem_zipIdx hmem with ⟨_, hk, _⟩
      omega
  · have haf := Bool.eq_false_iff.mpr ha
    rw [haf]; simp

lemma bl0_lt {li : Nat} (hli : li < 60) : bl0.getD li 0 < Nat.pow 2 344 :=
  lt_two_pow_of_testBit fun j hj => by
    rw [testBit_bl0 hli]; simp [show ¬ (j < 344) by omega]

lemma testBit_bl9 {li fj : Nat} (hli : li < 60) :
    (bl9.getD li 0).testBit fj = (bl0.getD (rhoInv li) 0).testBit fj := by
  unfold bl9
  rw [getD_map_of_lt _ _ 0 0 (by simp [hli])]
  have hr : (List.range 60).getD li 0 = li := by
    rw [List.getD_eq_getElem _ _ (by simp [hli]), List.getElem_range]
  rw [hr]

lemma testBit_bl14 {li fj : Nat} (hli : li < 60) :
    (bl14.getD li 0).testBit fj = (bl0.getD (rhoLab.getD li 0) 0).testBit fj := by
  unfold bl14
  rw [getD_map_of_lt _ _ 0 0 (by simp [hli])]
  have hr : (List.range 60).getD li 0 = li := by
    rw [List.getD_eq_getElem _ _ (by simp [hli]), List.getElem_range]
  rw [hr]

lemma pad384_mem_lt {xs : List Nat} {B : Nat} (hB : 0 < B) (h : ∀ x ∈ xs, x < B) :
    ∀ y ∈ pad384 xs, y < B := by
  intro y hy
  unfold pad384 at hy
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with (((((((((((h0 | h0) | h0) | h0) | h0) | h0) | h0) | h0) | h0) | h0) | h0) | h0)
  · exact h y (List.mem_of_mem_take h0)
  · rcases h0 with rfl | rfl | rfl | rfl <;> exact hB
  · exact h y (List.mem_of_mem_drop (List.mem_of_mem_take h0))
  · rcases h0 with rfl | rfl | rfl | rfl <;> exact hB
  · exact h y (List.mem_of_mem_drop (List.mem_of_mem_take h0))
  · rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hB
  · exact h y (List.mem_of_mem_drop (List.mem_of_mem_take h0))
  · rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hB
  · exact h y (List.mem_of_mem_drop (List.mem_of_mem_take h0))
  · rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hB
  · exact h y (List.mem_of_mem_drop (List.mem_of_mem_take h0))
  · rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hB

lemma testBit_disjTab384 {fi fj : Nat} (hfi : fi < 344) (hfj : fj < 344) :
    ((disjTab384 >>> (384 * fiToLB fi)).testBit (fiToLB fj) = true) ↔
      ∀ li < 60, (ofs0.getD fi 0).testBit li = true → (ofs0.getD fj 0).testBit li = false := by
  unfold disjTab384
  set xs := ofs0.map fun f =>
    toLaneMask (mask344 ^^^ (bitsOf60 7 f []).foldl (fun acc li => acc ||| bl0.getD li 0) 0)
  have hxs_len : xs.length = 344 := by simp [xs, ofs0_len]
  have hpad := pad384_spec hxs_len
  have hlt : ∀ y ∈ pad384 xs, y < Nat.pow 2 384 :=
    pad384_mem_lt (Nat.two_pow_pos 384) fun y hy => by
      rcases List.mem_map.mp hy with ⟨f, _, rfl⟩
      exact B384_eq ▸ (toLaneMask_lt _).1
  rw [testBit_packDC_shift (by omega) (by rw [hpad.1]; norm_num) hlt
      (by rw [hpad.1]; exact (fiToLB_spec hfi).1) (fiToLB_spec hfj).1,
      hpad.2 fi hfi]
  have hxs_get : xs.getD fi 0 = toLaneMask (mask344 ^^^ (bitsOf60 7 (ofs0.getD fi 0) []).foldl (fun acc li => acc ||| bl0.getD li 0) 0) :=
    getD_map_of_lt _ ofs0 0 0 (by rw [ofs0_len]; exact hfi)
  rw [hxs_get, testBit_toLaneMask _ hfj, Nat.testBit_xor,
      show mask344.testBit fj = true by unfold mask344; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true hfj],
      Bool.true_xor, Bool.not_eq_true', foldl_or_mask, Nat.zero_testBit, Bool.false_or, Bool.eq_false_iff, ne_eq]
  have hp := ofs0_props hfi
  have hbits := bitsOf60_spec 7 (ofs0.getD fi 0) [] hp.1 (by omega) (by simp) List.nodup_nil
  rw [List.any_eq_true]
  push Not
  constructor
  · intro h li hli hbit
    have hmem : li ∈ bitsOf60 7 (ofs0.getD fi 0) [] := (hbits.2 li).mpr (Or.inr hbit)
    have hfalse := h li hmem
    rw [testBit_bl0 hli, hp.2.2.1 li hli hbit, decide_eq_true hfj] at hfalse
    exact Bool.eq_false_iff.mpr hfalse
  · intro h li hmem hbl
    have hbit : (ofs0.getD fi 0).testBit li = true := by
      rcases (hbits.2 li).mp hmem with hnil | hbt
      · cases hnil
      · exact hbt
    have hli : li < 60 := by
      by_contra hge
      have := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hp.1 (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
      rw [hbit] at this; cases this
    rw [testBit_bl0 hli, hp.2.2.1 li hli hbit, decide_eq_true hfj] at hbl
    rw [h li hli hbit] at hbl; cases hbl

lemma disjTab384_same_lane_zero {fi : Nat} (hfi : fi < 344) :
    laneOf (disjTab384 >>> (384 * fiToLB fi)) (fiToLB fi / 64) = 0 := by
  set k := fiToLB fi / 64
  have hk : k < 6 := (fiToLB_spec hfi).2.2.1
  apply Nat.eq_of_testBit_eq; intro b
  rw [Nat.zero_testBit]
  by_cases hb : b < 64
  · rw [lane_testBit hb]
    unfold disjTab384
    set xs := ofs0.map fun f =>
      toLaneMask (mask344 ^^^ (bitsOf60 7 f []).foldl (fun acc li => acc ||| bl0.getD li 0) 0)
    have hxs_len : xs.length = 344 := by simp [xs, ofs0_len]
    have hpad := pad384_spec hxs_len
    have hlt : ∀ y ∈ pad384 xs, y < Nat.pow 2 384 :=
      pad384_mem_lt (Nat.two_pow_pos 384) fun y hy => by
        rcases List.mem_map.mp hy with ⟨f, _, rfl⟩
        exact B384_eq ▸ (toLaneMask_lt _).1
    rw [testBit_packDC_shift (by omega) (by rw [hpad.1]; norm_num) hlt
        (by rw [hpad.1]; exact (fiToLB_spec hfi).1) (by omega), hpad.2 fi hfi]
    have hxs_get : xs.getD fi 0 = toLaneMask (mask344 ^^^ (bitsOf60 7 (ofs0.getD fi 0) []).foldl (fun acc li => acc ||| bl0.getD li 0) 0) := by
      simp [xs, List.getD_eq_getElem?_getD, ofs0_len, hfi]
    rw [hxs_get]
    by_cases hvalid : (k < 2 ∧ b < 60) ∨ (2 ≤ k ∧ b < 56)
    · have hex : ∃ fj < 344, fiToLB fj = 64 * k + b := by
        rcases hvalid with ⟨hk2, hb60⟩ | ⟨hk2, hb56⟩
        · interval_cases k
          · exact ⟨b, by omega, by unfold fiToLB; simp [hb60]⟩
          · exact ⟨60 + b, by omega, by unfold fiToLB; split_ifs <;> omega⟩
        · interval_cases k
          · exact ⟨120 + b, by omega, by unfold fiToLB; split_ifs <;> omega⟩
          · exact ⟨176 + b, by omega, by unfold fiToLB; split_ifs <;> omega⟩
          · exact ⟨232 + b, by omega, by unfold fiToLB; split_ifs <;> omega⟩
          · exact ⟨288 + b, by omega, by unfold fiToLB; split_ifs <;> omega⟩
      obtain ⟨fj, hfj, heq⟩ := hex
      rw [← heq]
      have hback : (toLaneMask (mask344 ^^^ (bitsOf60 7 (ofs0.getD fi 0) []).foldl (fun acc li => acc ||| bl0.getD li 0) 0)).testBit (fiToLB fj) =
          (disjTab384 >>> (384 * fiToLB fi)).testBit (fiToLB fj) := by
        unfold disjTab384
        rw [testBit_packDC_shift (by omega) (by rw [hpad.1]; norm_num) hlt
            (by rw [hpad.1]; exact (fiToLB_spec hfi).1) (fiToLB_spec hfj).1, hpad.2 fi hfi, hxs_get]
      rw [hback]
      apply Bool.eq_false_iff.mpr
      intro htr
      have hdisj := (testBit_disjTab384 hfi hfj).mp htr
      have hkj : fiToLB fj / 64 = k := by rw [heq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, add_zero]
      have h1 : (ofs0.getD fi 0).testBit (v0EOrdered.getD k 0) = true := by
        rw [(ofs0_props hfi).2.2.2 k hk]; simp [k]
      have h2 : (ofs0.getD fj 0).testBit (v0EOrdered.getD k 0) = true := by
        rw [(ofs0_props hfj).2.2.2 k hk, hkj]; simp
      have hv60 : v0EOrdered.getD k 0 < 60 := by
        by_contra hge
        have := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (ofs0_props hfi).1 (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
        rw [h1] at this; cases this
      rw [hdisj _ hv60 h1] at h2; cases h2
    · rw [testBit_toLaneMask_general]
      interval_cases k <;> simp at hvalid <;> split_ifs <;> first | rfl | omega
  · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hb)))

lemma testBit_c09Tab384 {fi fj : Nat} (hfi : fi < 344) (hfj : fj < 344) :
    ((c09Tab384 >>> (384 * fiToLB fi)).testBit (fiToLB fj) = true) ↔
      ∀ li1 < 60, ∀ li2 < 60, li1 ≠ li2 →
        (ofs0.getD fi 0).testBit li1 = true → (ofs0.getD fi 0).testBit li2 = true →
        (ofs0.getD fj 0).testBit (rhoInv li1) = true → (ofs0.getD fj 0).testBit (rhoInv li2) = false := by
  unfold c09Tab384
  set xs := ofs0.map fun f =>
    let (_, bad) := (bitsOf60 7 f []).foldl (fun (seen, bad) li =>
      let b := bl9.getD li 0; (seen ||| b, bad ||| (seen &&& b))) (0, 0)
    toLaneMask (mask344 ^^^ bad)
  have hxs_len : xs.length = 344 := by simp [xs, ofs0_len]
  have hpad := pad384_spec hxs_len
  have hlt : ∀ y ∈ pad384 xs, y < Nat.pow 2 384 :=
    pad384_mem_lt (Nat.two_pow_pos 384) fun y hy => by
      rcases List.mem_map.mp hy with ⟨f, _, rfl⟩
      exact B384_eq ▸ (toLaneMask_lt _).1
  rw [testBit_packDC_shift (by omega) (by rw [hpad.1]; norm_num) hlt
      (by rw [hpad.1]; exact (fiToLB_spec hfi).1) (fiToLB_spec hfj).1, hpad.2 fi hfi]
  have hxs_get : xs.getD fi 0 =
      toLaneMask (mask344 ^^^ ((bitsOf60 7 (ofs0.getD fi 0) []).foldl (fun (seen, bad) li =>
        let b := bl9.getD li 0; (seen ||| b, bad ||| (seen &&& b))) (0, 0)).2) := by
    dsimp only [xs]; rw [getD_map_of_lt _ ofs0 0 0 (by rw [ofs0_len]; exact hfi)]
  rw [hxs_get, testBit_toLaneMask _ hfj, Nat.testBit_xor,
      show mask344.testBit fj = true by unfold mask344; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true hfj],
      Bool.true_xor, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
  have hp := ofs0_props hfi
  have hbits := bitsOf60_spec 7 (ofs0.getD fi 0) [] hp.1 (by omega) (by simp) List.nodup_nil
  rw [foldl_seen_bad _ hbits.1 (fun li => bl9.getD li 0)]
  have hbl9_iff : ∀ li < 60, (bl9.getD li 0).testBit fj = true ↔ (ofs0.getD fj 0).testBit (rhoInv li) = true := by
    intro li hli
    have hri : rhoInv li < 60 := (rhoLab_props (rhoLab_props hli).1).1
    rw [testBit_bl9 hli, testBit_bl0 hri, decide_eq_true hfj, Bool.and_true]
    constructor
    · intro h; by_cases ha : a0Ordered.contains (rhoInv li) = true
      · rw [ha] at h; exact h
      · have haf := Bool.eq_false_iff.mpr ha; rw [haf] at h; cases h
    · intro h
      rw [(ofs0_props hfj).2.2.1 _ hri h]; exact h
  constructor
  · intro hno li1 hli1 li2 hli2 hne hf1 hf2 hj1
    apply Bool.eq_false_iff.mpr; intro hj2
    exact hno ⟨li1, (hbits.2 li1).mpr (Or.inr hf1), li2, (hbits.2 li2).mpr (Or.inr hf2),
      hne, (hbl9_iff li1 hli1).mpr hj1, (hbl9_iff li2 hli2).mpr hj2⟩
  · rintro h ⟨li1, hm1, li2, hm2, hne, hb1, hb2⟩
    have hf1 : (ofs0.getD fi 0).testBit li1 = true := by rcases (hbits.2 li1).mp hm1 with h0 | h0; cases h0; exact h0
    have hf2 : (ofs0.getD fi 0).testBit li2 = true := by rcases (hbits.2 li2).mp hm2 with h0 | h0; cases h0; exact h0
    have hli1 : li1 < 60 := by
      by_contra hge; have := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hp.1 (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge))); rw [hf1] at this; cases this
    have hli2 : li2 < 60 := by
      by_contra hge; have := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hp.1 (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge))); rw [hf2] at this; cases this
    have hj1 := (hbl9_iff li1 hli1).mp hb1
    have hj2 := (hbl9_iff li2 hli2).mp hb2
    rw [h li1 hli1 li2 hli2 hne hf1 hf2 hj1] at hj2; cases hj2

lemma testBit_c014Tab384 {fi fj : Nat} (hfi : fi < 344) (hfj : fj < 344) :
    ((c014Tab384 >>> (384 * fiToLB fi)).testBit (fiToLB fj) = true) ↔
      ∀ li1 < 60, ∀ li2 < 60, li1 ≠ li2 →
        (ofs0.getD fi 0).testBit li1 = true → (ofs0.getD fi 0).testBit li2 = true →
        (ofs0.getD fj 0).testBit (rhoLab.getD li1 0) = true → (ofs0.getD fj 0).testBit (rhoLab.getD li2 0) = false := by
  unfold c014Tab384
  set xs := ofs0.map fun f =>
    let (_, bad) := (bitsOf60 7 f []).foldl (fun (seen, bad) li =>
      let b := bl14.getD li 0; (seen ||| b, bad ||| (seen &&& b))) (0, 0)
    toLaneMask (mask344 ^^^ bad)
  have hxs_len : xs.length = 344 := by simp [xs, ofs0_len]
  have hpad := pad384_spec hxs_len
  have hlt : ∀ y ∈ pad384 xs, y < Nat.pow 2 384 :=
    pad384_mem_lt (Nat.two_pow_pos 384) fun y hy => by
      rcases List.mem_map.mp hy with ⟨f, _, rfl⟩
      exact B384_eq ▸ (toLaneMask_lt _).1
  rw [testBit_packDC_shift (by omega) (by rw [hpad.1]; norm_num) hlt
      (by rw [hpad.1]; exact (fiToLB_spec hfi).1) (fiToLB_spec hfj).1, hpad.2 fi hfi]
  have hxs_get : xs.getD fi 0 =
      toLaneMask (mask344 ^^^ ((bitsOf60 7 (ofs0.getD fi 0) []).foldl (fun (seen, bad) li =>
        let b := bl14.getD li 0; (seen ||| b, bad ||| (seen &&& b))) (0, 0)).2) := by
    dsimp only [xs]; rw [getD_map_of_lt _ ofs0 0 0 (by rw [ofs0_len]; exact hfi)]
  rw [hxs_get, testBit_toLaneMask _ hfj, Nat.testBit_xor,
      show mask344.testBit fj = true by unfold mask344; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true hfj],
      Bool.true_xor, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
  have hp := ofs0_props hfi
  have hbits := bitsOf60_spec 7 (ofs0.getD fi 0) [] hp.1 (by omega) (by simp) List.nodup_nil
  rw [foldl_seen_bad _ hbits.1 (fun li => bl14.getD li 0)]
  have hbl14_iff : ∀ li < 60, (bl14.getD li 0).testBit fj = true ↔ (ofs0.getD fj 0).testBit (rhoLab.getD li 0) = true := by
    intro li hli
    have hr : rhoLab.getD li 0 < 60 := (rhoLab_props hli).1
    rw [testBit_bl14 hli, testBit_bl0 hr, decide_eq_true hfj, Bool.and_true]
    constructor
    · intro h; by_cases ha : a0Ordered.contains (rhoLab.getD li 0) = true
      · rw [ha] at h; exact h
      · have haf := Bool.eq_false_iff.mpr ha; rw [haf] at h; cases h
    · intro h
      rw [(ofs0_props hfj).2.2.1 _ hr h]; exact h
  constructor
  · intro hno li1 hli1 li2 hli2 hne hf1 hf2 hj1
    apply Bool.eq_false_iff.mpr; intro hj2
    exact hno ⟨li1, (hbits.2 li1).mpr (Or.inr hf1), li2, (hbits.2 li2).mpr (Or.inr hf2),
      hne, (hbl14_iff li1 hli1).mpr hj1, (hbl14_iff li2 hli2).mpr hj2⟩
  · rintro h ⟨li1, hm1, li2, hm2, hne, hb1, hb2⟩
    have hf1 : (ofs0.getD fi 0).testBit li1 = true := by rcases (hbits.2 li1).mp hm1 with h0 | h0; cases h0; exact h0
    have hf2 : (ofs0.getD fi 0).testBit li2 = true := by rcases (hbits.2 li2).mp hm2 with h0 | h0; cases h0; exact h0
    have hli1 : li1 < 60 := by
      by_contra hge; have := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hp.1 (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge))); rw [hf1] at this; cases this
    have hli2 : li2 < 60 := by
      by_contra hge; have := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hp.1 (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge))); rw [hf2] at this; cases this
    have hj1 := (hbl14_iff li1 hli1).mp hb1
    have hj2 := (hbl14_iff li2 hli2).mp hb2
    rw [h li1 hli1 li2 hli2 hne hf1 hf2 hj1] at hj2; cases hj2

lemma testBit_byPtTab384 {p fi : Nat} (hp : p < 36) (hfi : fi < 344) :
    (byPtTab384 >>> (384 * p)).testBit (fiToLB fi) = (ofs0.getD fi 0).testBit (a0Ordered.getD p 0) := by
  unfold byPtTab384
  set xs := a0Ordered.map fun li => toLaneMask (bl0.getD li 0)
  have hlen : xs.length = 36 := by simp [xs, a0Ordered_len]
  have hlt : ∀ y ∈ xs, y < Nat.pow 2 384 := fun y hy => by
    rcases List.mem_map.mp hy with ⟨li, _, rfl⟩; exact B384_eq ▸ (toLaneMask_lt _).1
  rw [testBit_packDC_shift (by omega) (by rw [hlen]; norm_num) hlt (by omega) (fiToLB_spec hfi).1]
  have hget : xs.getD p 0 = toLaneMask (bl0.getD (a0Ordered.getD p 0) 0) :=
    getD_map_of_lt _ a0Ordered 0 0 (by rw [a0Ordered_len]; exact hp)
  rw [hget, testBit_toLaneMask _ hfi, testBit_bl0 (a0Ordered_props hp).1]
  have hmem : a0Ordered.contains (a0Ordered.getD p 0) = true := by
    rw [List.contains_iff_mem]
    exact mem_iff_getD.mpr ⟨p, by rw [a0Ordered_len]; exact hp, rfl⟩
  rw [hmem, decide_eq_true hfi]; rfl

lemma testBit_ptMaskTab384 {fi p : Nat} (hfi : fi < 344) (hp : p < 36) :
    (ptMaskTab384 >>> (36 * fiToLB fi)).testBit p = (ofs0.getD fi 0).testBit (a0Ordered.getD p 0) := by
  unfold ptMaskTab384
  set xs := ofs0.map fun f =>
    (a0Ordered.zipIdx).foldl (fun acc (li, pi) => if f.testBit li then acc ||| (1 <<< pi) else acc) 0
  have hxs_len : xs.length = 344 := by simp [xs, ofs0_len]
  have hpad := pad384_spec hxs_len
  have hlt : ∀ y ∈ pad384 xs, y < 2^36 :=
    pad384_mem_lt (by norm_num) fun y hy => by
      rcases List.mem_map.mp hy with ⟨f, _, rfl⟩
      exact lt_two_pow_of_testBit fun j hj => by
        change (a0Ordered.zipIdx.foldl (fun acc (x : Nat × Nat) => if f.testBit x.1 then acc ||| (1 <<< x.2) else acc) 0).testBit j = false
        rw [foldl_or_bit (p := fun li : Nat => f.testBit li)]
        simp only [Nat.zero_testBit, Bool.false_or]
        apply Bool.eq_false_iff.mpr; intro h
        rw [List.any_eq_true] at h
        obtain ⟨⟨li, pi⟩, hmem, hcond⟩ := h
        rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases List.mem_zipIdx hmem with ⟨_, hpi, _⟩
        have := a0Ordered_len; omega
  rw [testBit_packDC_shift (by omega) (by rw [hpad.1]; norm_num) hlt
      (by rw [hpad.1]; exact (fiToLB_spec hfi).1) hp, hpad.2 fi hfi]
  have hget : xs.getD fi 0 =
      (a0Ordered.zipIdx).foldl (fun acc (li, pi) => if (ofs0.getD fi 0).testBit li then acc ||| (1 <<< pi) else acc) 0 :=
    getD_map_of_lt _ ofs0 0 0 (by rw [ofs0_len]; exact hfi)
  rw [hget]
  change (a0Ordered.zipIdx.foldl (fun acc (x : Nat × Nat) => if (ofs0.getD fi 0).testBit x.1 then acc ||| (1 <<< x.2) else acc) 0).testBit p = _
  rw [foldl_or_bit (p := fun li : Nat => (ofs0.getD fi 0).testBit li)]
  simp only [Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  have halen := a0Ordered_len
  constructor
  · rintro ⟨⟨li, k⟩, hmem, hbit, rfl⟩
    rcases List.mem_zipIdx hmem with ⟨_, hk, hval⟩
    simp only [Nat.zero_add, Nat.sub_zero] at hk hval
    rw [List.getD_eq_getElem _ _ hk, ← hval]; exact hbit
  · intro hbit
    refine ⟨(a0Ordered[p]'(by omega), p), ?_, ?_, rfl⟩
    · have : (a0Ordered.zipIdx)[p]'(by simp [halen, hp]) = (a0Ordered[p]'(by omega), p) := by simp
      rw [← this]; exact List.getElem_mem _
    · rw [List.getD_eq_getElem a0Ordered 0 (by omega)] at hbit; exact hbit

lemma ofs0Tab_getD {fi : Nat} (hfi : fi < 344) :
    ((ofs0Tab >>> (60 * fi)) &&& mask60) = ofs0.getD fi 0 := by
  unfold ofs0Tab mask60
  exact packDC_getD_mask (by omega) (by rw [ofs0_len]; norm_num)
    (fun x hx => by
      obtain ⟨j, hj, rfl⟩ := mem_iff_getD.mp hx
      have hj' : j < 344 := by rw [← ofs0_len]; exact hj
      exact (ofs0_props hj').1)
    (by rw [ofs0_len]; exact hfi)

lemma pow_lt_natPow {m n : Nat} (h : m < n) : 2^m < Nat.pow 2 n :=
  Nat.pow_lt_pow_right (by omega) h

lemma ofs0IdxPack_spec {fi : Nat} (hfi : fi < 344) :
    ofs0IdxPack bl0Tab (ofs0.getD fi 0) = fi := by
  unfold ofs0IdxPack
  have hp := ofs0_props hfi
  have hbits := bitsOf60_spec 7 (ofs0.getD fi 0) [] hp.1 (by omega) (by simp) List.nodup_nil
  have hblT : ∀ li < 60, ((bl0Tab >>> (344 * li)) &&& mask344) = bl0.getD li 0 := fun li hli => by
    unfold bl0Tab mask344
    exact packDC_getD_mask (by omega) (by rw [bl0_len]; norm_num)
      (fun x hx => by
        obtain ⟨j, hj, rfl⟩ := mem_iff_getD.mp hx
        have hj' : j < 60 := by rw [← bl0_len]; exact hj
        exact bl0_lt hj')
      (by rw [bl0_len]; exact hli)
  have hw_eq : (bitsOf60 7 (ofs0.getD fi 0) []).foldl (fun acc li => acc &&& ((bl0Tab >>> (344 * li)) &&& mask344)) mask344 = 2^fi := by
    apply Nat.eq_of_testBit_eq; intro fj
    rw [Nat.testBit_two_pow, foldl_and_mask]
    have hm : mask344.testBit fj = decide (fj < 344) := by
      unfold mask344; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    rw [hm]
    by_cases hfj : fj < 344
    · simp only [hfj, decide_true, Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, decide_eq_true_eq]
      constructor
      · intro hall
        have hsub : ∀ b < 60, (ofs0.getD fi 0).testBit b = true → (ofs0.getD fj 0).testBit b = true := by
          intro b hb hfb
          have hmem : b ∈ bitsOf60 7 (ofs0.getD fi 0) [] := (hbits.2 b).mpr (Or.inr hfb)
          have hb1 := hall b hmem
          rw [hblT b hb, testBit_bl0 hb, hp.2.2.1 b hb hfb, decide_eq_true hfj] at hb1
          exact hb1
        have hfeq : ofs0.getD fi 0 = ofs0.getD fj 0 := by
          have hpg := ofs0_props hfj
          have hle_gen : ∀ (f g : Nat) (l : List Nat),
              (∀ b ∈ l, f.testBit b = true → g.testBit b = true) →
              l.countP (fun b => f.testBit b) ≤ l.countP (fun b => g.testBit b) := by
            intro f g l
            induction l with
            | nil => intro _; simp
            | cons c cs ihc =>
              intro hs
              have hc := hs c (List.mem_cons_self ..)
              have htail := ihc (fun x hx => hs x (List.mem_cons_of_mem c hx))
              simp only [List.countP_cons]
              cases hfc : f.testBit c <;> cases hgc : g.testBit c
              · simp; exact htail
              · simp; omega
              · exfalso; have := hc hfc; rw [hgc] at this; cases this
              · simp; omega
          have hle_cnt : ∀ (f g : Nat) (l : List Nat),
              (∀ b ∈ l, f.testBit b = true → g.testBit b = true) →
              l.countP (fun b => f.testBit b) = l.countP (fun b => g.testBit b) →
              ∀ b ∈ l, f.testBit b = g.testBit b := by
            intro f g l
            induction l with
            | nil => intro _ _ _ h; cases h
            | cons a as ih =>
              intro hs heq b hb
              have hle_tail := hle_gen f g as (fun x hx => hs x (List.mem_cons_of_mem a hx))
              have ha := hs a (List.mem_cons_self ..)
              have haeq : f.testBit a = g.testBit a := by
                simp only [List.countP_cons] at heq
                cases hfa : f.testBit a <;> cases hga : g.testBit a
                · rfl
                · rw [hfa, hga] at heq; simp at heq; omega
                · exfalso; have := ha hfa; rw [hga] at this; cases this
                · rfl
              rcases List.mem_cons.mp hb with rfl | hb'
              · exact haeq
              · simp only [List.countP_cons, haeq] at heq
                exact ih (fun x hx => hs x (List.mem_cons_of_mem a hx)) (by omega) b hb'
          have hagree := hle_cnt _ _ (List.range 60) (fun b hb => hsub b (List.mem_range.mp hb)) (by rw [hp.2.1, hpg.2.1])
          apply Nat.eq_of_testBit_eq; intro b
          by_cases hb : b < 60
          · exact hagree b (List.mem_range.mpr hb)
          · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hp.1 (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hb))),
                Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hpg.1 (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hb)))]
        exact ofs0_inj hfi hfj hfeq
      · rintro rfl li hmem
        have hfb : (ofs0.getD fi 0).testBit li = true := by rcases (hbits.2 li).mp hmem with h0 | h0; cases h0; exact h0
        have hli : li < 60 := by
          by_contra hge; have := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hp.1 (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge))); rw [hfb] at this; cases this
        rw [hblT li hli, testBit_bl0 hli, hp.2.2.1 li hli hfb, decide_eq_true hfi]; exact hfb
    · simp only [hfj, decide_false, Bool.false_and]
      exact (decide_eq_false (by omega)).symm
  rw [hw_eq]
  have hw_lt : 2^fi < Nat.pow 2 512 := pow_lt_natPow (by omega)
  have hw_ne : 2^fi ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos fi)
  have hp9 := (piv9_testBit hw_ne hw_lt).2
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hp9
  exact hp9.symm

-- ============================================================
-- 5. SWAR Search Soundness (Module C)
-- ============================================================

structure ValidOF (F : Fin 6 → Nat) : Prop where
  lt344 : ∀ k : Fin 6, F k < 344
  bucket : ∀ k : Fin 6, fiToLB (F k) / 64 = k.val
  disj : ∀ k1 k2 : Fin 6, k1 ≠ k2 → (disjTab384 >>> (384 * fiToLB (F k1))).testBit (fiToLB (F k2)) = true
  cover : ∀ p < 36, ∃ k : Fin 6, (ptMaskTab384 >>> (36 * fiToLB (F k))).testBit p = true

structure GoodHalf (F : Fin 6 → Nat) (r a i : Nat) : Prop where
  a_lt : a < B384
  a_lane : ∀ k < 6, laneOf a k < 2^60
  i_lt : i < B384
  i_vals : ∀ k < 6, laneOf i k = 0 ∨ laneOf i k = 3
  i_disj_a : ∀ k < 6, laneOf i k = 3 → laneOf a k = 0
  avail : ∀ k : Fin 6, laneOf i k.val = 0 → a.testBit (fiToLB (F k)) = true
  rem_ok : ∀ p < 36, r.testBit p = true → ∀ k : Fin 6, laneOf i k.val = 3 →
    (ptMaskTab384 >>> (36 * fiToLB (F k))).testBit p = false

lemma laneOf_lt (x k : Nat) : laneOf x k < 2^64 := Nat.mod_lt _ (by norm_num)

lemma laneOf_and (x y k : Nat) : laneOf (x &&& y) k = laneOf x k &&& laneOf y k := by
  apply Nat.eq_of_testBit_eq; intro b
  by_cases hb : b < 64
  · rw [lane_testBit hb, Nat.testBit_land, Nat.testBit_land, lane_testBit hb, lane_testBit hb]
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (laneOf_lt _ _) (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hb))),
        Nat.testBit_land, Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (laneOf_lt _ _) (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hb))),
        Bool.false_and]

lemma laneOf_or (x y k : Nat) : laneOf (x ||| y) k = laneOf x k ||| laneOf y k := by
  apply Nat.eq_of_testBit_eq; intro b
  by_cases hb : b < 64
  · rw [lane_testBit hb, Nat.testBit_lor, Nat.testBit_lor, lane_testBit hb, lane_testBit hb]
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (laneOf_lt _ _) (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hb))),
        Nat.testBit_lor, Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (laneOf_lt _ _) (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hb))),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (laneOf_lt _ _) (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hb))),
        Bool.false_or]

lemma laneOf_three_shift {k0 k : Nat} (hk0 : k0 < 6) (_hk : k < 6) :
    laneOf (3 <<< (64 * k0)) k = if k = k0 then 3 else 0 := by
  apply Nat.eq_of_testBit_eq; intro b
  by_cases hb : b < 64
  · rw [lane_testBit hb, Nat.testBit_shiftLeft]
    by_cases heq : k = k0
    · subst heq; simp [show 64 * k ≤ 64 * k + b by omega, show 64 * k + b - 64 * k = b by omega]
    · simp only [heq, ↓reduceIte, Nat.zero_testBit]
      by_cases hge : 64 * k0 ≤ 64 * k + b
      · have hgt : 2 ≤ 64 * k + b - 64 * k0 := by omega
        have : (3 : Nat).testBit (64 * k + b - 64 * k0) = false :=
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by norm_num : 3 < 2^2) (Nat.pow_le_pow_right (by omega) hgt))
        simp [hge, this]
      · simp [hge]
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (laneOf_lt _ _) (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hb)))]
    split_ifs
    · exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by norm_num : 3 < 2^64) (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hb)))).symm
    · simp

lemma three_shift_lt {k0 : Nat} (hk0 : k0 < 6) : 3 <<< (64 * k0) < B384 := by
  rw [B384_eq]; apply lt_two_pow_of_testBit; intro j hj
  rw [Nat.testBit_shiftLeft]
  by_cases hge : 64 * k0 ≤ j
  · have : (3 : Nat).testBit (j - 64 * k0) = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by norm_num : 3 < 2^2) (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hge, this]
  · simp [hge]

lemma or_lt_B384 {x y : Nat} (hx : x < B384) (hy : y < B384) : x ||| y < B384 := by
  rw [B384_eq] at hx hy ⊢
  apply lt_two_pow_of_testBit; intro j hj
  rw [Nat.testBit_lor,
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hj)),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) hj))]; rfl

lemma goodHalf_w_props {F : Fin 6 → Nat} {r a i : Nat} (hF : ValidOF F) (hG : GoodHalf F r a i) :
    (a ||| i) < B384 ∧ (∀ k < 6, 0 < laneOf (a ||| i) k) ∧ (∀ k < 6, laneOf (a ||| i) k < 2^60) ∧
    ((laneL - (a ||| i)) &&& laneL) = 0 := by
  have hw_lt : a ||| i < B384 := or_lt_B384 hG.a_lt hG.i_lt
  have hpos : ∀ k < 6, 0 < laneOf (a ||| i) k := fun k hk => by
    rw [laneOf_or]
    rcases hG.i_vals k hk with hi0 | hi3
    · rw [hi0, Nat.or_zero]
      have hav := hG.avail ⟨k, hk⟩ hi0
      have hlb := fiToLB_spec (hF.lt344 ⟨k, hk⟩)
      have hdiv : fiToLB (F ⟨k, hk⟩) / 64 = k := hF.bucket ⟨k, hk⟩
      have hdm : 64 * k + fiToLB (F ⟨k, hk⟩) % 64 = fiToLB (F ⟨k, hk⟩) := by
        have := Nat.div_add_mod (fiToLB (F ⟨k, hk⟩)) 64; omega
      have hbit : (laneOf a k).testBit (fiToLB (F ⟨k, hk⟩) % 64) = true := by
        rw [lane_testBit (by omega), hdm]; exact hav
      by_contra h0; have : laneOf a k = 0 := by omega
      rw [this, Nat.zero_testBit] at hbit; cases hbit
    · rw [hi3, hG.i_disj_a k hk hi3, Nat.zero_or]; omega
  have hbd : ∀ k < 6, laneOf (a ||| i) k < 2^60 := fun k hk => by
    rw [laneOf_or]
    rcases hG.i_vals k hk with hi0 | hi3
    · rw [hi0, Nat.or_zero]; exact hG.a_lane k hk
    · rw [hi3, hG.i_disj_a k hk hi3, Nat.zero_or]; norm_num
  refine ⟨hw_lt, hpos, hbd, ?_⟩
  by_contra hne
  obtain ⟨k, hk, h0⟩ := swar_empty hw_lt hbd hne
  have := hpos k hk; omega

lemma goodHalf_step_self {F : Fin 6 → Nat} {r a i : Nat} (hF : ValidOF F) (hG : GoodHalf F r a i)
    (k0 : Fin 6) (hi0 : laneOf i k0.val = 0) :
    let lb := fiToLB (F k0)
    GoodHalf F (r ^^^ (r &&& (ptMaskTab384 >>> (36 * lb))))
      (a &&& (disjTab384 >>> (384 * lb)))
      (i ||| (3 <<< (64 * k0.val))) := by
  set lb := fiToLB (F k0)
  have hlt344 := hF.lt344 k0
  have hdiv := hF.bucket k0
  refine ⟨lt_of_le_of_lt Nat.and_le_left hG.a_lt, ?_, or_lt_B384 hG.i_lt (three_shift_lt k0.isLt), ?_, ?_, ?_, ?_⟩
  · intro k hk; rw [laneOf_and]; exact lt_of_le_of_lt Nat.and_le_left (hG.a_lane k hk)
  · intro k hk
    rw [laneOf_or, laneOf_three_shift k0.isLt hk]
    by_cases heq : k = k0.val
    · subst heq; rw [if_pos rfl, hi0, Nat.zero_or]; exact Or.inr rfl
    · rw [if_neg heq, Nat.or_zero]; exact hG.i_vals k hk
  · intro k hk hi3
    rw [laneOf_or, laneOf_three_shift k0.isLt hk] at hi3
    rw [laneOf_and]
    by_cases heq : k = k0.val
    · subst heq
      have h0 := disjTab384_same_lane_zero hlt344
      rw [hdiv] at h0
      change laneOf a k0.val &&& laneOf (disjTab384 >>> (384 * lb)) k0.val = 0
      rw [h0, Nat.and_zero]
    · rw [if_neg heq, Nat.or_zero] at hi3
      rw [hG.i_disj_a k hk hi3, Nat.zero_and]
  · intro k hik
    rw [laneOf_or, laneOf_three_shift k0.isLt k.isLt] at hik
    have hne : k ≠ k0 := by
      intro heq; subst heq; rw [if_pos rfl, hi0, Nat.zero_or] at hik; omega
    have hnev : k.val ≠ k0.val := fun h => hne (Fin.ext h)
    rw [if_neg hnev, Nat.or_zero] at hik
    rw [Nat.testBit_land, hG.avail k hik, hF.disj k0 k hne.symm]; rfl
  · intro p hp hrb k hik
    rw [Nat.testBit_xor, Nat.testBit_land] at hrb
    have hrp : r.testBit p = true := by cases hr : r.testBit p <;> simp [hr] at hrb ⊢
    have hpm0 : (ptMaskTab384 >>> (36 * lb)).testBit p = false := by
      rw [hrp, Bool.true_and] at hrb
      cases hm : (ptMaskTab384 >>> (36 * lb)).testBit p <;> simp [hm] at hrb ⊢
    rw [laneOf_or, laneOf_three_shift k0.isLt k.isLt] at hik
    by_cases heq : k = k0
    · subst heq; exact hpm0
    · have hnev : k.val ≠ k0.val := fun h => heq (Fin.ext h)
      rw [if_neg hnev, Nat.or_zero] at hik
      exact hG.rem_ok p hp hrp k hik

lemma goodHalf_step_other {F : Fin 6 → Nat} {r a i mask : Nat} (hG : GoodHalf F r a i)
    (hmask : ∀ k : Fin 6, mask.testBit (fiToLB (F k)) = true) :
    GoodHalf F r (a &&& mask) i := by
  refine ⟨lt_of_le_of_lt Nat.and_le_left hG.a_lt, ?_, hG.i_lt, hG.i_vals, ?_, ?_, hG.rem_ok⟩
  · intro k hk; rw [laneOf_and]; exact lt_of_le_of_lt Nat.and_le_left (hG.a_lane k hk)
  · intro k hk hi3; rw [laneOf_and, hG.i_disj_a k hk hi3, Nat.zero_and]
  · intro k hik; rw [Nat.testBit_land, hG.avail k hik, hmask k]; rfl

theorem checkSWAR_sound {F9 F14 : Fin 6 → Nat}
    (hF9 : ValidOF F9) (hF14 : ValidOF F14)
    (h914 : ∀ k1 k2 : Fin 6, (c09Tab384 >>> (384 * fiToLB (F9 k1))).testBit (fiToLB (F14 k2)) = true)
    (h149 : ∀ k1 k2 : Fin 6, (c014Tab384 >>> (384 * fiToLB (F14 k1))).testBit (fiToLB (F9 k2)) = true) :
    ∀ fuel mode pool r1 a1 i1 r2 a2 i2 cert,
      GoodHalf F9 r1 a1 i1 → GoodHalf F14 r2 a2 i2 →
      (mode = 1 → pool < B384 ∧ ∃ k : Fin 6, pool.testBit (fiToLB (F9 k)) = true ∧ laneOf i1 k.val = 0) →
      (mode ≠ 0 → mode ≠ 1 → pool < B384 ∧ ∃ k : Fin 6, pool.testBit (fiToLB (F14 k)) = true ∧ laneOf i2 k.val = 0) →
      checkSWAR disjTab384 c09Tab384 c014Tab384 byPtTab384 ptMaskTab384 fuel mode pool r1 a1 i1 r2 a2 i2 cert = 0 := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro mode pool r1 a1 i1 r2 a2 i2 cert hG1 hG2 hm1 hm2
    unfold checkSWAR
    by_cases hmode0 : mode = 0
    · subst hmode0
      simp only [beq_self_eq_true, ↓reduceIte]
      have hw1 := goodHalf_w_props hF9 hG1
      simp only [hw1.2.2.2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      set w1 := a1 ||| i1
      set u1 := (laneL - (w1 &&& (w1 - laneO))) &&& laneL
      by_cases hu1 : u1 ≠ 0
      · simp only [bne_iff_ne, ne_eq, hu1, not_false_eq_true, ↓reduceIte]
        obtain ⟨k, hk, hshift, huniq⟩ := swar_unit hw1.1 hw1.2.1 hw1.2.2.1 hu1
        have hik0 : laneOf i1 k = 0 := by
          rcases hG1.i_vals k hk with h0 | h3
          · exact h0
          · exfalso
            have hw1k : laneOf w1 k = 3 := by rw [laneOf_or, h3, hG1.i_disj_a k hk h3, Nat.zero_or]
            have b0 := huniq 0 (by omega) (by rw [hw1k]; rfl)
            have b1 := huniq 1 (by omega) (by rw [hw1k]; rfl)
            omega
        have hav := hG1.avail ⟨k, hk⟩ hik0
        have hlb_spec := fiToLB_spec (hF9.lt344 ⟨k, hk⟩)
        have hdiv : fiToLB (F9 ⟨k, hk⟩) / 64 = k := hF9.bucket ⟨k, hk⟩
        have hdm : 64 * k + fiToLB (F9 ⟨k, hk⟩) % 64 = fiToLB (F9 ⟨k, hk⟩) := by
          have := Nat.div_add_mod (fiToLB (F9 ⟨k, hk⟩)) 64; omega
        have hwbit : (laneOf w1 k).testBit (fiToLB (F9 ⟨k, hk⟩) % 64) = true := by
          rw [lane_testBit (by omega), hdm, Nat.testBit_lor, hav, Bool.true_or]
        have hpiv := huniq _ hlb_spec.2.1 hwbit
        have hlb_eq : shiftOf u1 + piv6 ((w1 >>> shiftOf u1) &&& mask60) = fiToLB (F9 ⟨k, hk⟩) := by
          rw [← hpiv, hshift, hdm]
        rw [hlb_eq, hshift]
        exact ih 0 0 _ _ _ _ _ _ cert
          (goodHalf_step_self hF9 hG1 ⟨k, hk⟩ hik0)
          (goodHalf_step_other hG2 (h914 ⟨k, hk⟩))
          (fun h => by cases h) (fun h => absurd rfl h)
      · push Not at hu1
        simp only [hu1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hw2 := goodHalf_w_props hF14 hG2
        simp only [hw2.2.2.2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        set w2 := a2 ||| i2
        set u2 := (laneL - (w2 &&& (w2 - laneO))) &&& laneL
        by_cases hu2 : u2 ≠ 0
        · simp only [bne_iff_ne, ne_eq, hu2, not_false_eq_true, ↓reduceIte]
          obtain ⟨k, hk, hshift, huniq⟩ := swar_unit hw2.1 hw2.2.1 hw2.2.2.1 hu2
          have hik0 : laneOf i2 k = 0 := by
            rcases hG2.i_vals k hk with h0 | h3
            · exact h0
            · exfalso
              have hw2k : laneOf w2 k = 3 := by rw [laneOf_or, h3, hG2.i_disj_a k hk h3, Nat.zero_or]
              have b0 := huniq 0 (by omega) (by rw [hw2k]; rfl)
              have b1 := huniq 1 (by omega) (by rw [hw2k]; rfl)
              omega
          have hav := hG2.avail ⟨k, hk⟩ hik0
          have hlb_spec := fiToLB_spec (hF14.lt344 ⟨k, hk⟩)
          have hdiv : fiToLB (F14 ⟨k, hk⟩) / 64 = k := hF14.bucket ⟨k, hk⟩
          have hdm : 64 * k + fiToLB (F14 ⟨k, hk⟩) % 64 = fiToLB (F14 ⟨k, hk⟩) := by
            have := Nat.div_add_mod (fiToLB (F14 ⟨k, hk⟩)) 64; omega
          have hwbit : (laneOf w2 k).testBit (fiToLB (F14 ⟨k, hk⟩) % 64) = true := by
            rw [lane_testBit (by omega), hdm, Nat.testBit_lor, hav, Bool.true_or]
          have hpiv := huniq _ hlb_spec.2.1 hwbit
          have hlb_eq : shiftOf u2 + piv6 ((w2 >>> shiftOf u2) &&& mask60) = fiToLB (F14 ⟨k, hk⟩) := by
            rw [← hpiv, hshift, hdm]
          rw [hlb_eq, hshift]
          exact ih 0 0 _ _ _ _ _ _ cert
            (goodHalf_step_other hG1 (h149 ⟨k, hk⟩))
            (goodHalf_step_self hF14 hG2 ⟨k, hk⟩ hik0)
            (fun h => by cases h) (fun h => absurd rfl h)
        · push Not at hu2
          simp only [hu2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          set tag := cert % 72
          by_cases htag : tag < 36
          · simp only [htag, ↓reduceIte]
            by_cases hr1 : r1.testBit tag = true
            · simp only [hr1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨k, hcov⟩ := hF9.cover tag htag
              have hik0 : laneOf i1 k.val = 0 := by
                rcases hG1.i_vals k.val k.isLt with h0 | h3
                · exact h0
                · have := hG1.rem_ok tag htag hr1 k h3; rw [hcov] at this; cases this
              have hbp : (byPtTab384 >>> (384 * tag)).testBit (fiToLB (F9 k)) = true := by
                rw [testBit_byPtTab384 htag (hF9.lt344 k), ← testBit_ptMaskTab384 (hF9.lt344 k) htag]; exact hcov
              set c := a1 &&& (byPtTab384 >>> (384 * tag))
              have hc_bit : c.testBit (fiToLB (F9 k)) = true := by
                rw [Nat.testBit_land, hG1.avail k hik0, hbp]; rfl
              have hc_ne : c ≠ 0 := fun h0 => by rw [h0, Nat.zero_testBit] at hc_bit; cases hc_bit
              simp only [beq_iff_eq, hc_ne, ↓reduceIte]
              exact ih 1 c r1 a1 i1 r2 a2 i2 (cert / 72) hG1 hG2
                (fun _ => ⟨lt_of_le_of_lt Nat.and_le_left hG1.a_lt, k, hc_bit, hik0⟩)
                (fun _ h => absurd rfl h)
            · have hr1f : r1.testBit tag = false := Bool.eq_false_iff.mpr hr1
              simp [hr1f]
          · simp only [htag, ↓reduceIte]
            set p := tag - 36
            have hp36 : p < 36 := by omega
            by_cases hr2 : r2.testBit p = true
            · simp only [hr2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨k, hcov⟩ := hF14.cover p hp36
              have hik0 : laneOf i2 k.val = 0 := by
                rcases hG2.i_vals k.val k.isLt with h0 | h3
                · exact h0
                · have := hG2.rem_ok p hp36 hr2 k h3; rw [hcov] at this; cases this
              have hbp : (byPtTab384 >>> (384 * p)).testBit (fiToLB (F14 k)) = true := by
                rw [testBit_byPtTab384 hp36 (hF14.lt344 k), ← testBit_ptMaskTab384 (hF14.lt344 k) hp36]; exact hcov
              set c := a2 &&& (byPtTab384 >>> (384 * p))
              have hc_bit : c.testBit (fiToLB (F14 k)) = true := by
                rw [Nat.testBit_land, hG2.avail k hik0, hbp]; rfl
              have hc_ne : c ≠ 0 := fun h0 => by rw [h0, Nat.zero_testBit] at hc_bit; cases hc_bit
              simp only [beq_iff_eq, hc_ne, ↓reduceIte]
              exact ih 2 c r1 a1 i1 r2 a2 i2 (cert / 72) hG1 hG2
                (fun h => by cases h)
                (fun _ _ => ⟨lt_of_le_of_lt Nat.and_le_left hG2.a_lt, k, hc_bit, hik0⟩)
            · have hr2f : r2.testBit p = false := Bool.eq_false_iff.mpr hr2
              simp [hr2f]
    · simp only [beq_iff_eq, hmode0, ↓reduceIte]
      by_cases hmode1 : mode = 1
      · subst hmode1
        simp only [↓reduceIte]
        obtain ⟨hplt, k, hpbit, hik0⟩ := hm1 rfl
        set lb := piv9 pool
        set pool' := pool ^^^ (1 <<< lb)
        by_cases hmatch : lb = fiToLB (F9 k)
        · have hsh : (lb &&& 0x1c0) = 64 * k.val := by
            rw [hmatch, (fiToLB_spec (hF9.lt344 k)).2.2.2, hF9.bucket k]
          have hsub : checkSWAR disjTab384 c09Tab384 c014Tab384 byPtTab384 ptMaskTab384 fuel 0 0
              (r1 ^^^ (r1 &&& (ptMaskTab384 >>> (36 * lb))))
              (a1 &&& (disjTab384 >>> (384 * lb)))
              (i1 ||| (3 <<< (lb &&& 0x1c0)))
              r2 (a2 &&& (c09Tab384 >>> (384 * lb))) i2 cert = 0 := by
            rw [hsh, hmatch]
            exact ih 0 0 _ _ _ _ _ _ cert
              (goodHalf_step_self hF9 hG1 k hik0)
              (goodHalf_step_other hG2 (h914 k))
              (fun h => by cases h) (fun h => absurd rfl h)
          split_ifs
          · exact hsub
          · simp
        · have hp'bit : pool'.testBit (fiToLB (F9 k)) = true := by
            rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
                decide_eq_false hmatch, hpbit]; rfl
          have hp'_ne : pool' ≠ 0 := fun h0 => by rw [h0, Nat.zero_testBit] at hp'bit; cases hp'bit
          have hp'_lt : pool' < B384 := by
            rw [B384_eq] at hplt ⊢
            have hp_ne : pool ≠ 0 := fun h0 => by rw [h0, Nat.zero_testBit] at hpbit; cases hpbit
            have hlb_lt : lb < 384 := by
              by_contra hge
              have h1 := (piv9_testBit hp_ne (lt_trans hplt (Nat.pow_lt_pow_right (by omega) (by omega)))).2
              have h2 := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hplt (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
              rw [h1] at h2; cases h2
            exact lt_two_pow_of_testBit fun j hj => by
              rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
                  decide_eq_false (by omega),
                  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hplt (Nat.pow_le_pow_right (by omega) hj))]; rfl
          simp only [hp'_ne, ↓reduceIte]
          split_ifs
          · rfl
          · exact ih 1 pool' r1 a1 i1 r2 a2 i2 _ hG1 hG2
              (fun _ => ⟨hp'_lt, k, hp'bit, hik0⟩) (fun _ h => absurd rfl h)
      · simp only [hmode1, ↓reduceIte]
        obtain ⟨hplt, k, hpbit, hik0⟩ := hm2 hmode0 hmode1
        set lb := piv9 pool
        set pool' := pool ^^^ (1 <<< lb)
        by_cases hmatch : lb = fiToLB (F14 k)
        · have hsh : (lb &&& 0x1c0) = 64 * k.val := by
            rw [hmatch, (fiToLB_spec (hF14.lt344 k)).2.2.2, hF14.bucket k]
          have hsub : checkSWAR disjTab384 c09Tab384 c014Tab384 byPtTab384 ptMaskTab384 fuel 0 0
              r1 (a1 &&& (c014Tab384 >>> (384 * lb))) i1
              (r2 ^^^ (r2 &&& (ptMaskTab384 >>> (36 * lb))))
              (a2 &&& (disjTab384 >>> (384 * lb)))
              (i2 ||| (3 <<< (lb &&& 0x1c0))) cert = 0 := by
            rw [hsh, hmatch]
            exact ih 0 0 _ _ _ _ _ _ cert
              (goodHalf_step_other hG1 (h149 k))
              (goodHalf_step_self hF14 hG2 k hik0)
              (fun h => by cases h) (fun h => absurd rfl h)
          split_ifs
          · exact hsub
          · simp
        · have hp'bit : pool'.testBit (fiToLB (F14 k)) = true := by
            rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
                decide_eq_false hmatch, hpbit]; rfl
          have hp'_ne : pool' ≠ 0 := fun h0 => by rw [h0, Nat.zero_testBit] at hp'bit; cases hp'bit
          have hp'_lt : pool' < B384 := by
            rw [B384_eq] at hplt ⊢
            have hp_ne : pool ≠ 0 := fun h0 => by rw [h0, Nat.zero_testBit] at hpbit; cases hpbit
            have hlb_lt : lb < 384 := by
              by_contra hge
              have h1 := (piv9_testBit hp_ne (lt_trans hplt (Nat.pow_lt_pow_right (by omega) (by omega)))).2
              have h2 := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hplt (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
              rw [h1] at h2; cases h2
            exact lt_two_pow_of_testBit fun j hj => by
              rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
                  decide_eq_false (by omega),
                  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hplt (Nat.pow_le_pow_right (by omega) hj))]; rfl
          simp only [hp'_ne, ↓reduceIte]
          split_ifs
          · rfl
          · exact ih 2 pool' r1 a1 i1 r2 a2 i2 _ hG1 hG2
              (fun h => by cases h) (fun _ _ => ⟨hp'_lt, k, hp'bit, hik0⟩)

-- ============================================================
-- 6. Geometric Bridge: Cover6 → ValidOF & Equivariance (Module B)
-- ============================================================

def decEdgeNat (e : Nat) : Finset (Fin 6) :=
  Finset.univ.filter fun u : Fin 6 => e.testBit u.val

def decEdge (ei : Nat) : Finset (Fin 6) := decEdgeNat (allEdges.getD ei 0)

def decMatchNat (m : Nat) : Finset (Finset (Fin 6)) :=
  (Finset.univ.filter fun ei : Fin 15 => m.testBit ei.val).image fun ei => decEdge ei.val

def decMatch (mi : Nat) : Finset (Finset (Fin 6)) := decMatchNat (allMatchings.getD mi 0)

def decLabel (li : Nat) : Finset (Finset (Finset (Fin 6))) :=
  let p := allLabels.getD li (0, 0)
  {decMatch p.1, decMatch p.2}

def checkDecFacts : Bool :=
  (List.range 15).all (fun ei =>
    let e := allEdges.getD ei 0
    e < 64 && (List.range 6).countP (fun u => e.testBit u) == 2) &&
  (List.range 15).all (fun i => (List.range 15).all fun j => i == j || allEdges.getD i 0 != allEdges.getD j 0) &&
  (List.range 15).all (fun mi =>
    let m := allMatchings.getD mi 0
    m < (1 <<< 15) && (List.range 15).countP (fun ei => m.testBit ei) == 3 &&
    (List.range 15).all (fun ei => (List.range 15).all fun ej =>
      !(ei < ej) || !m.testBit ei || !m.testBit ej || (allEdges.getD ei 0 &&& allEdges.getD ej 0) == 0)) &&
  (List.range 15).all (fun i => (List.range 15).all fun j => i == j || allMatchings.getD i 0 != allMatchings.getD j 0) &&
  (List.range 15).all (fun a => (List.range 15).all fun b => (List.range 15).all fun c =>
    !(a < b && b < c) ||
    (allEdges.getD a 0 &&& allEdges.getD b 0) != 0 ||
    (allEdges.getD a 0 &&& allEdges.getD c 0) != 0 ||
    (allEdges.getD b 0 &&& allEdges.getD c 0) != 0 ||
    allMatchings.contains ((1 <<< a) ||| (1 <<< b) ||| (1 <<< c))) &&
  (List.range 60).all (fun li =>
    let p := allLabels.getD li (0, 0)
    p.1 < p.2 && p.2 < 15 && (allMatchings.getD p.1 0 &&& allMatchings.getD p.2 0) == 0) &&
  (List.range 60).all (fun i => (List.range 60).all fun j => i == j || allLabels.getD i (0, 0) != allLabels.getD j (0, 0)) &&
  (List.range 15).all (fun i => (List.range 15).all fun j =>
    !(i < j) || (allMatchings.getD i 0 &&& allMatchings.getD j 0) != 0 || allLabels.contains (i, j)) &&
  (List.range 15).all (fun mi => req0.contains mi == !(allMatchings.getD mi 0).testBit 0) &&
  (List.range 60).all (fun li =>
    let p := allLabels.getD li (0, 0)
    a0Ordered.contains li == (!(allMatchings.getD p.1 0).testBit 0 && !(allMatchings.getD p.2 0).testBit 0)) &&
  (List.range 60).all (fun li =>
    !a0Ordered.contains li || allowed0.contains (li, allLabels.getD li (0, 0))) &&
  (List.range 6).all (fun k => a0Ordered.contains (v0EOrdered.getD k 0)) &&
  (List.range 15).all (fun mi =>
    (req0.foldl (fun a m => a ||| (1 <<< m)) 0).testBit mi == !(allMatchings.getD mi 0).testBit 0) &&
  (req0.foldl (fun a m => a ||| (1 <<< m)) 0) < (1 <<< 15) &&
  (List.range 15).countP (fun mi => (req0.foldl (fun a m => a ||| (1 <<< m)) 0).testBit mi) == 12

theorem decFacts_true : checkDecFacts = true := by decide +kernel

lemma card_filter_fin {n : Nat} (p : Nat → Bool) :
    (Finset.univ.filter fun u : Fin n => p u.val).card = (List.range n).countP p := by
  have h1 : (Finset.univ.filter fun u : Fin n => p u.val).card =
      ((List.finRange n).filter fun u : Fin n => p u.val).length := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1; ext u; simp
  rw [h1, ← List.countP_eq_length_filter]
  have h2 : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem (by simp)
    intro i h1 h2; simp
  rw [h2, List.countP_map]; rfl

lemma isPM6_iff_disj (M : Finset (Finset (Fin 6))) :
    isPM6 M ↔ M.card = 3 ∧ (∀ e ∈ M, e.card = 2) ∧ (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) := by
  constructor
  · rintro ⟨hc, h2, hu⟩
    refine ⟨hc, h2, fun e he f hf hne => Finset.disjoint_left.mpr fun v hve hvf => ?_⟩
    obtain ⟨e0, _, huniq⟩ := hu v
    exact hne ((huniq e ⟨he, hve⟩).trans (huniq f ⟨hf, hvf⟩).symm)
  · rintro ⟨hc, h2, hd⟩
    refine ⟨hc, h2, fun v => ?_⟩
    have hbi : (M.biUnion id).card = 6 := by
      have hid : M.biUnion id = M.biUnion (fun e => e) := rfl
      rw [hid, Finset.card_biUnion (fun e he f hf hne => hd e he f hf hne)]
      have : ∑ e ∈ M, e.card = ∑ _e ∈ M, 2 := Finset.sum_congr rfl fun e he => h2 e he
      rw [this, Finset.sum_const, hc]; rfl
    have huniv : M.biUnion id = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hbi)
    have hv : v ∈ M.biUnion id := huniv ▸ Finset.mem_univ v
    obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
    refine ⟨e, ⟨he, hve⟩, fun f ⟨hf, hvf⟩ => ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hd f hf e he hne) hvf hve

lemma decEdgeNat_inj {e1 e2 : Nat} (h1 : e1 < 64) (h2 : e2 < 64) (heq : decEdgeNat e1 = decEdgeNat e2) :
    e1 = e2 := by
  apply Nat.eq_of_testBit_eq; intro u
  by_cases hu : u < 6
  · have hm : (⟨u, hu⟩ : Fin 6) ∈ decEdgeNat e1 ↔ (⟨u, hu⟩ : Fin 6) ∈ decEdgeNat e2 := by rw [heq]
    simp only [decEdgeNat, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact Bool.eq_iff_iff.mpr hm
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (show e1 < 2^6 by omega) (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hu))),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (show e2 < 2^6 by omega) (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hu)))]

lemma decEdge_lt64 {ei : Nat} (hei : ei < 15) : allEdges.getD ei 0 < 64 := by
  have h := decFacts_true; unfold checkDecFacts at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at h
  exact (h.1.1.1.1.1.1.1.1.1.1.1.1.1.1 ei hei).1

lemma decEdge_card {ei : Nat} (hei : ei < 15) : (decEdge ei).card = 2 := by
  have h := decFacts_true; unfold checkDecFacts at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at h
  unfold decEdge decEdgeNat; rw [card_filter_fin]; exact (h.1.1.1.1.1.1.1.1.1.1.1.1.1.1 ei hei).2

lemma decEdge_inj {i j : Nat} (hi : i < 15) (hj : j < 15) (heq : decEdge i = decEdge j) : i = j := by
  have h := decFacts_true; unfold checkDecFacts at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at h
  have hne := h.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i hi j hj
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hne
  rcases hne with rfl | hne'
  · rfl
  · exact absurd (decEdgeNat_inj (decEdge_lt64 hi) (decEdge_lt64 hj) heq) hne'

lemma decEdge_disj_iff {i j : Nat} (hi : i < 15) (_hj : j < 15) :
    Disjoint (decEdge i) (decEdge j) ↔ (allEdges.getD i 0 &&& allEdges.getD j 0) = 0 := by
  rw [Finset.disjoint_left]
  constructor
  · intro hd
    apply Nat.eq_of_testBit_eq; intro u
    rw [Nat.zero_testBit, Nat.testBit_land]
    by_cases hu : u < 6
    · cases h1 : (allEdges.getD i 0).testBit u
      · rfl
      · apply Bool.eq_false_iff.mpr; intro h2
        rw [Bool.true_and] at h2
        have m1 : (⟨u, hu⟩ : Fin 6) ∈ decEdge i := by
          simp only [decEdge, decEdgeNat, Finset.mem_filter, Finset.mem_univ, true_and]; exact h1
        have m2 : (⟨u, hu⟩ : Fin 6) ∈ decEdge j := by
          simp only [decEdge, decEdgeNat, Finset.mem_filter, Finset.mem_univ, true_and]; exact h2
        exact hd m1 m2
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (show allEdges.getD i 0 < 2^6 by have := decEdge_lt64 hi; omega)
            (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hu)))]; rfl
  · intro h0 u hu1 hu2
    simp only [decEdge, decEdgeNat, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
    have hbit := congrArg (fun x => x.testBit u.val) h0
    rw [Nat.testBit_land, Nat.zero_testBit, hu1, hu2] at hbit; cases hbit

lemma exists_decEdge (e : Finset (Fin 6)) (he : e.card = 2) : ∃ i < 15, decEdge i = e := by
  set S : Finset (Finset (Fin 6)) := Finset.univ.image (fun i : Fin 15 => decEdge i.val)
  set P : Finset (Finset (Fin 6)) := (Finset.univ : Finset (Fin 6)).powersetCard 2
  have hsub : S ⊆ P := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, decEdge_card i.isLt⟩
  have hcardS : S.card = 15 := by
    rw [Finset.card_image_of_injective _ (fun a b hab => Fin.ext (decEdge_inj a.isLt b.isLt hab))]; simp
  have hcardP : P.card = 15 := by simp [P, Finset.card_powersetCard]; decide
  have hSP : S = P := Finset.eq_of_subset_of_card_le hsub (by omega)
  have heS : e ∈ S := hSP.symm ▸ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, he⟩
  rcases Finset.mem_image.mp heS with ⟨i, _, rfl⟩
  exact ⟨i.val, i.isLt, rfl⟩

lemma decEdge_mem_decMatchNat {m ei : Nat} (hei : ei < 15) :
    decEdge ei ∈ decMatchNat m ↔ m.testBit ei = true := by
  unfold decMatchNat
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, heq⟩; have := decEdge_inj j.isLt hei heq; subst this; exact hj
  · intro hm; exact ⟨⟨ei, hei⟩, hm, rfl⟩

lemma decMatchNat_inj {m1 m2 : Nat} (h1 : m1 < 2^15) (h2 : m2 < 2^15) (heq : decMatchNat m1 = decMatchNat m2) :
    m1 = m2 := by
  apply Nat.eq_of_testBit_eq; intro ei
  by_cases hei : ei < 15
  · have hm : decEdge ei ∈ decMatchNat m1 ↔ decEdge ei ∈ decMatchNat m2 := by rw [heq]
    rw [decEdge_mem_decMatchNat hei, decEdge_mem_decMatchNat hei] at hm
    exact Bool.eq_iff_iff.mpr hm
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hei))),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hei)))]

lemma decMatch_props {mi : Nat} (hmi : mi < 15) :
    allMatchings.getD mi 0 < 2^15 ∧ isPM6 (decMatch mi) := by
  have h := decFacts_true; unfold checkDecFacts at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at h
  have hm := h.1.1.1.1.1.1.1.1.1.1.1.1.2 mi hmi
  have hlt : allMatchings.getD mi 0 < 2^15 := by simpa [Nat.shiftLeft_eq] using hm.1.1
  rw [isPM6_iff_disj]
  refine ⟨hlt, ?_, ?_, ?_⟩
  · unfold decMatch decMatchNat
    rw [Finset.card_image_of_injective _ (fun a b hab => Fin.ext (decEdge_inj a.isLt b.isLt hab)), card_filter_fin]
    exact hm.1.2
  · intro e he; rcases Finset.mem_image.mp he with ⟨ei, _, rfl⟩; exact decEdge_card ei.isLt
  · intro e he f hf hne
    rcases Finset.mem_image.mp he with ⟨ei, hei, rfl⟩
    rcases Finset.mem_image.mp hf with ⟨ej, hej, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hei hej
    have hne' : ei.val ≠ ej.val := fun h => hne (by rw [h])
    rw [decEdge_disj_iff ei.isLt ej.isLt]
    rcases Nat.lt_or_gt_of_ne hne' with hlt' | hgt'
    · have h0 := hm.2 ei.val ei.isLt ej.val ej.isLt
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at h0
      rcases h0 with ((hc | hc) | hc) | hc
      · exact absurd hlt' hc
      · rw [hei] at hc; cases hc
      · rw [hej] at hc; cases hc
      · exact hc
    · have h0 := hm.2 ej.val ej.isLt ei.val ei.isLt
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at h0
      rcases h0 with ((hc | hc) | hc) | hc
      · exact absurd hgt' hc
      · rw [hej] at hc; cases hc
      · rw [hei] at hc; cases hc
      · rw [Nat.and_comm]; exact hc

lemma decMatch_inj {i j : Nat} (hi : i < 15) (hj : j < 15) (heq : decMatch i = decMatch j) : i = j := by
  have h := decFacts_true; unfold checkDecFacts at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at h
  have hne := h.1.1.1.1.1.1.1.1.1.1.1.2 i hi j hj
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hne
  rcases hne with rfl | hne'
  · rfl
  · exact absurd (decMatchNat_inj (decMatch_props hi).1 (decMatch_props hj).1 heq) hne'

lemma decMatch_disj_iff {i j : Nat} (hi : i < 15) (_hj : j < 15) :
    Disjoint (decMatch i) (decMatch j) ↔ (allMatchings.getD i 0 &&& allMatchings.getD j 0) = 0 := by
  rw [Finset.disjoint_left]
  constructor
  · intro hd
    apply Nat.eq_of_testBit_eq; intro ei
    rw [Nat.zero_testBit, Nat.testBit_land]
    by_cases hei : ei < 15
    · cases h1 : (allMatchings.getD i 0).testBit ei
      · rfl
      · apply Bool.eq_false_iff.mpr; intro h2
        rw [Bool.true_and] at h2
        exact hd ((decEdge_mem_decMatchNat hei).mpr h1) ((decEdge_mem_decMatchNat hei).mpr h2)
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (decMatch_props hi).1 (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hei)))]; rfl
  · intro h0 e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨ei, hei, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hei
    have hej := (decEdge_mem_decMatchNat ei.isLt).mp he2
    have hbit := congrArg (fun x => x.testBit ei.val) h0
    rw [Nat.testBit_land, Nat.zero_testBit, hei, hej] at hbit; cases hbit

lemma exists_decMatch (M : Finset (Finset (Fin 6))) (hM : isPM6 M) :
    ∃ mi < 15, decMatch mi = M := by
  rw [isPM6_iff_disj] at hM
  obtain ⟨hcard, h2, hdisj⟩ := hM
  obtain ⟨e1, e2, e3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hcard
  obtain ⟨i1, hi1, rfl⟩ := exists_decEdge e1 (h2 _ (by simp))
  obtain ⟨i2, hi2, rfl⟩ := exists_decEdge e2 (h2 _ (by simp))
  obtain ⟨i3, hi3, rfl⟩ := exists_decEdge e3 (h2 _ (by simp))
  have hsort : ∃ a b c : Nat, a < b ∧ b < c ∧ c < 15 ∧
      ({decEdge i1, decEdge i2, decEdge i3} : Finset (Finset (Fin 6))) = {decEdge a, decEdge b, decEdge c} := by
    have n12 : i1 ≠ i2 := fun h => h12 (by rw [h])
    have n13 : i1 ≠ i3 := fun h => h13 (by rw [h])
    have n23 : i2 ≠ i3 := fun h => h23 (by rw [h])
    rcases Nat.lt_or_gt_of_ne n12 with l12 | l21 <;>
    rcases Nat.lt_or_gt_of_ne n13 with l13 | l31 <;>
    rcases Nat.lt_or_gt_of_ne n23 with l23 | l32
    · exact ⟨i1, i2, i3, l12, l23, hi3, rfl⟩
    · exact ⟨i1, i3, i2, l13, l32, hi2, by ext x; simp [or_comm]⟩
    · omega
    · exact ⟨i3, i1, i2, l31, l12, hi2, by ext x; simp [or_comm, or_left_comm]⟩
    · exact ⟨i2, i1, i3, l21, l13, hi3, by ext x; simp; tauto⟩
    · omega
    · exact ⟨i2, i3, i1, l23, l31, hi1, by ext x; simp [or_comm, or_left_comm]⟩
    · exact ⟨i3, i2, i1, l32, l21, hi1, by ext x; simp [or_comm, or_left_comm]⟩
  obtain ⟨a, b, c, hab, hbc, hc15, hset⟩ := hsort
  rw [hset] at hdisj ⊢
  have dab : (allEdges.getD a 0 &&& allEdges.getD b 0) = 0 :=
    (decEdge_disj_iff (by omega) (by omega)).mp (hdisj (decEdge a) (by simp) (decEdge b) (by simp) (fun h => by have := decEdge_inj (by omega) (by omega) h; omega))
  have dac : (allEdges.getD a 0 &&& allEdges.getD c 0) = 0 :=
    (decEdge_disj_iff (by omega) hc15).mp (hdisj (decEdge a) (by simp) (decEdge c) (by simp) (fun h => by have := decEdge_inj (by omega) hc15 h; omega))
  have dbc : (allEdges.getD b 0 &&& allEdges.getD c 0) = 0 :=
    (decEdge_disj_iff (by omega) hc15).mp (hdisj (decEdge b) (by simp) (decEdge c) (by simp) (fun h => by have := decEdge_inj (by omega) hc15 h; omega))
  have h := decFacts_true; unfold checkDecFacts at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at h
  have hmem := h.1.1.1.1.1.1.1.1.1.1.2 a (by omega) b (by omega) c hc15
  simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne,
    List.contains_iff_mem, dab, dac, dbc, hab, hbc] at hmem
  have hmem' : (1 <<< a ||| 1 <<< b ||| 1 <<< c) ∈ allMatchings := by
    rcases hmem with (((h1 | h1) | h1) | h1) | hm
    · cases h1
    · exact absurd rfl h1
    · exact absurd rfl h1
    · exact absurd rfl h1
    · exact hm
  obtain ⟨mi, hmi, hget⟩ := mem_iff_getD.mp hmem'
  have hmi15 : mi < 15 := by rw [← allMatchings_len]; exact hmi
  refine ⟨mi, hmi15, ?_⟩
  ext e
  constructor
  · intro he
    rcases Finset.mem_image.mp he with ⟨ei, hei, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hei
    rw [hget, Nat.testBit_lor, Nat.testBit_lor, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
        one_mul, one_mul, one_mul, Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow] at hei
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hei
    rcases hei with (rfl | rfl) | rfl <;> simp
  · intro he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
    · rw [decMatch, decEdge_mem_decMatchNat (by omega), hget]
      simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]

lemma decLabel_props {li : Nat} (hli : li < 60) :
    (allLabels.getD li (0, 0)).1 < (allLabels.getD li (0, 0)).2 ∧
    (allLabels.getD li (0, 0)).2 < 15 ∧ isEL6 (decLabel li) := by
  have h := decFacts_true; unfold checkDecFacts at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at h
  have hl := h.1.1.1.1.1.1.1.1.1.2 li hli
  have hp1 : (allLabels.getD li (0, 0)).1 < 15 := Nat.lt_trans hl.1.1 hl.1.2
  have hne : decMatch (allLabels.getD li (0, 0)).1 ≠ decMatch (allLabels.getD li (0, 0)).2 := fun heq => by
    have := decMatch_inj hp1 hl.1.2 heq; exact Nat.ne_of_lt hl.1.1 this
  have hdj : Disjoint (decMatch (allLabels.getD li (0, 0)).1) (decMatch (allLabels.getD li (0, 0)).2) :=
    (decMatch_disj_iff hp1 hl.1.2).mpr hl.2
  refine ⟨hl.1.1, hl.1.2, ?_, ?_, ?_⟩
  · unfold decLabel; exact Finset.card_pair hne
  · intro M hM; unfold decLabel at hM; simp only [Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl
    · exact (decMatch_props hp1).2
    · exact (decMatch_props hl.1.2).2
  · intro M hM N hN hMN
    unfold decLabel at hM hN; simp only [Finset.mem_insert, Finset.mem_singleton] at hM hN
    rcases hM with rfl | rfl <;> rcases hN with rfl | rfl
    · exact absurd rfl hMN
    · exact hdj
    · exact hdj.symm
    · exact absurd rfl hMN

lemma decLabel_inj {i j : Nat} (hi : i < 60) (hj : j < 60) (heq : decLabel i = decLabel j) : i = j := by
  have pi := decLabel_props hi
  have pj := decLabel_props hj
  have hpeq : allLabels.getD i (0, 0) = allLabels.getD j (0, 0) := by
    have ha1 : (allLabels.getD i (0, 0)).1 < (allLabels.getD i (0, 0)).2 := pi.1
    have ha2 : (allLabels.getD i (0, 0)).2 < 15 := pi.2.1
    have hb1 : (allLabels.getD j (0, 0)).1 < (allLabels.getD j (0, 0)).2 := pj.1
    have hb2 : (allLabels.getD j (0, 0)).2 < 15 := pj.2.1
    have h1 : decMatch (allLabels.getD i (0, 0)).1 ∈ decLabel j := by rw [← heq]; simp [decLabel]
    have h2 : decMatch (allLabels.getD i (0, 0)).2 ∈ decLabel j := by rw [← heq]; simp [decLabel]
    simp only [decLabel, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2
    · have := decMatch_inj (by omega) (by omega) e1
      have := decMatch_inj (by omega) (by omega) e2; omega
    · exact Prod.ext (decMatch_inj (by omega) (by omega) e1) (decMatch_inj (by omega) (by omega) e2)
    · have := decMatch_inj (by omega) (by omega) e1
      have := decMatch_inj (by omega) (by omega) e2; omega
    · have := decMatch_inj (by omega) (by omega) e1
      have := decMatch_inj (by omega) (by omega) e2; omega
  have h := decFacts_true; unfold checkDecFacts at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at h
  have hne := h.1.1.1.1.1.1.1.1.2 i hi j hj
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hne
  rcases hne with rfl | hne'
  · rfl
  · exact absurd hpeq hne'

lemma exists_decLabel (C : Finset (Finset (Finset (Fin 6)))) (hC : isEL6 C) :
    ∃ li < 60, decLabel li = C := by
  obtain ⟨hcard, hpm, hdisj⟩ := hC
  obtain ⟨M1, M2, hne, rfl⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨i, hi, rfl⟩ := exists_decMatch M1 (hpm _ (by simp))
  obtain ⟨j, hj, rfl⟩ := exists_decMatch M2 (hpm _ (by simp))
  have hij : i ≠ j := fun h => hne (by rw [h])
  have hpair : ∃ a b : Nat, a < b ∧ b < 15 ∧ ({decMatch i, decMatch j} : Finset (Finset (Finset (Fin 6)))) = {decMatch a, decMatch b} := by
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, hlt, hj, rfl⟩
    · exact ⟨j, i, hgt, hi, Finset.pair_comm _ _⟩
  obtain ⟨a, b, hab, hb15, heq⟩ := hpair
  rw [heq] at hdisj ⊢
  have hdj : (allMatchings.getD a 0 &&& allMatchings.getD b 0) = 0 :=
    (decMatch_disj_iff (by omega) hb15).mp (hdisj (decMatch a) (by simp) (decMatch b) (by simp) (fun h => by have := decMatch_inj (by omega) hb15 h; omega))
  have h := decFacts_true; unfold checkDecFacts at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at h
  have hm := h.1.1.1.1.1.1.1.2 a (by omega) b hb15
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne,
    List.contains_iff_mem, hdj, hab] at hm
  have hmem : (a, b) ∈ allLabels := by
    rcases hm with (hc | hc) | hm'
    · exact absurd trivial hc
    · exact absurd rfl hc
    · exact hm'
  obtain ⟨li, hli, hget⟩ := List.mem_iff_getElem.mp hmem
  have hli60 : li < 60 := by rw [← allLabels_len]; exact hli
  have hgd : allLabels.getD li (0, 0) = (a, b) := by rw [List.getD_eq_getElem _ _ hli]; exact hget
  exact ⟨li, hli60, by unfold decLabel; rw [hgd]⟩

lemma decMatch_mem_decLabel {mi li : Nat} (hmi : mi < 15) (hli : li < 60) :
    decMatch mi ∈ decLabel li ↔ mi = (allLabels.getD li (0, 0)).1 ∨ mi = (allLabels.getD li (0, 0)).2 := by
  have hl := decLabel_props hli
  unfold decLabel; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · exact Or.inl (decMatch_inj hmi (by omega) h)
    · exact Or.inr (decMatch_inj hmi hl.2.1 h)
  · rintro (rfl | rfl) <;> simp

-- Permutation equivariance for ANY (p, σ) matching ∀ u : Fin 6, p.getD u.val 0 = (σ u).val!
def MatchesPerm (p : List Nat) (σ : Equiv.Perm (Fin 6)) : Prop :=
  ∀ u : Fin 6, p.getD u.val 0 = (σ u).val

lemma foldl_findIdx {α : Type} [BEq α] [LawfulBEq α] (xs : List α) (q : α) (i0 : Nat)
    (hi : i0 < xs.length) (hnd : xs.Nodup) (hq : xs.getD i0 q = q) :
    (xs.zipIdx).foldl (fun acc (x, i) => if x == q then i else acc) 0 = i0 := by
  have hgen : ∀ (l : List (α × Nat)) (init : Nat),
      (∀ x ∈ l, x.1 = q → x.2 = i0) →
      (init = i0 ∨ ∃ x ∈ l, x.1 = q) →
      l.foldl (fun acc (x, i) => if x == q then i else acc) init = i0 := by
    intro l
    induction l with
    | nil => rintro init _ (rfl | ⟨x, hx, _⟩); rfl; cases hx
    | cons y ys ih =>
      intro init hall hor
      simp only [List.foldl_cons]
      by_cases hy : y.1 = q
      · simp only [hy, beq_self_eq_true, ↓reduceIte]
        have hy2 : y.2 = i0 := hall y (List.mem_cons_self ..) hy
        exact ih y.2 (fun x hx => hall x (List.mem_cons_of_mem _ hx)) (Or.inl hy2)
      · simp only [beq_iff_eq, hy, ↓reduceIte]
        apply ih init (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        rcases hor with rfl | ⟨x, hx, hxq⟩
        · exact Or.inl rfl
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact absurd hxq hy
          · exact Or.inr ⟨x, hx', hxq⟩
  have hget : xs[i0] = q := by rw [← List.getD_eq_getElem xs q hi]; exact hq
  apply hgen
  · intro ⟨x, k⟩ hmem hxq
    dsimp only at hxq
    rcases List.mem_zipIdx hmem with ⟨_, hk, hval⟩
    simp only [Nat.zero_add, Nat.sub_zero] at hk hval
    have : xs[k] = xs[i0] := by rw [← hval, hxq, hget]
    exact (List.Nodup.getElem_inj_iff hnd).mp this
  · right; refine ⟨(xs[i0], i0), ?_, hget⟩
    have : (xs.zipIdx)[i0]'(by simp [hi]) = (xs[i0], i0) := by simp
    rw [← this]; exact List.getElem_mem _

lemma allEdges_nodup : allEdges.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  have hi15 : i < 15 := by rw [← allEdges_len]; exact hi
  have hj15 : j < 15 := by rw [← allEdges_len]; exact hj
  have h := decFacts_true; unfold checkDecFacts at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at h
  have hne := h.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i hi15 j hj15
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hne
  rcases hne with rfl | hne'
  · rfl
  · exfalso; apply hne'; rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]; exact heq

lemma allMatchings_nodup : allMatchings.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  have hi15 : i < 15 := by rw [← allMatchings_len]; exact hi
  have hj15 : j < 15 := by rw [← allMatchings_len]; exact hj
  have h := decFacts_true; unfold checkDecFacts at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at h
  have hne := h.1.1.1.1.1.1.1.1.1.1.1.2 i hi15 j hj15
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hne
  rcases hne with rfl | hne'
  · rfl
  · exfalso; apply hne'; rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]; exact heq

lemma allLabels_nodup : allLabels.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  have hi60 : i < 60 := by rw [← allLabels_len]; exact hi
  have hj60 : j < 60 := by rw [← allLabels_len]; exact hj
  have h := decFacts_true; unfold checkDecFacts at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at h
  have hne := h.1.1.1.1.1.1.1.1.2 i hi60 j hj60
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hne
  rcases hne with rfl | hne'
  · rfl
  · exfalso; apply hne'; rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]; exact heq

lemma edgeIdx_spec {ei : Nat} (hei : ei < 15) : edgeIdx (allEdges.getD ei 0) = ei := by
  unfold edgeIdx
  have hlen : ei < allEdges.length := by rw [allEdges_len]; exact hei
  exact foldl_findIdx allEdges (allEdges.getD ei 0) ei hlen allEdges_nodup
    (by rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ hlen])

lemma matchIdx_spec {mi : Nat} (hmi : mi < 15) : matchIdx (allMatchings.getD mi 0) = mi := by
  unfold matchIdx
  have hlen : mi < allMatchings.length := by rw [allMatchings_len]; exact hmi
  exact foldl_findIdx allMatchings (allMatchings.getD mi 0) mi hlen allMatchings_nodup
    (by rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ hlen])

lemma foldl_or_bit_gen {α : Type} (xs : List α) (p : α → Bool) (g : α → Nat) (init j : Nat) :
    (xs.foldl (fun acc x => if p x then acc ||| (1 <<< g x) else acc) init).testBit j =
      (init.testBit j || xs.any (fun x => p x && decide (g x = j))) := by
  induction xs generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.any_cons, ih]
    by_cases hp : p a = true
    · simp only [hp, ↓reduceIte, Bool.true_and, Nat.testBit_lor, Nat.shiftLeft_eq, one_mul,
        Nat.testBit_two_pow, Bool.or_assoc]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_or]

lemma decLabel_permLabTable {p : List Nat} {σ : Equiv.Perm (Fin 6)} (hp : MatchesPerm p σ) :
    (permLabTable p).length = 60 ∧
    ∀ li < 60, (permLabTable p).getD li 0 < 60 ∧
      decLabel ((permLabTable p).getD li 0) = mapEqv (mapEqv (mapEqv σ)) (decLabel li) := by
  set e1 := mapEqv σ
  set e2 := mapEqv e1
  set e3 := mapEqv e2
  set eMap := allEdges.map fun e =>
    let e' := (List.range 6).foldl (fun acc u => if e.testBit u then acc ||| (1 <<< p.getD u 0) else acc) 0
    edgeIdx e'
  set mMap := allMatchings.map fun m =>
    let m' := (eMap.zipIdx).foldl (fun acc (ei', ei) => if m.testBit ei then acc ||| (1 <<< ei') else acc) 0
    matchIdx m'
  have heMap_len : eMap.length = 15 := by simp [eMap, allEdges_len]
  have heMap_spec : ∀ ei < 15, eMap.getD ei 0 < 15 ∧ decEdge (eMap.getD ei 0) = e1 (decEdge ei) := by
    intro ei hei
    obtain ⟨ei', hei', hdec⟩ := exists_decEdge (e1 (decEdge ei)) ((mapEqv_card σ _).trans (decEdge_card hei))
    have he'_eq : (List.range 6).foldl (fun acc u => if (allEdges.getD ei 0).testBit u then acc ||| (1 <<< p.getD u 0) else acc) 0 =
        allEdges.getD ei' 0 := by
      apply Nat.eq_of_testBit_eq; intro v
      rw [foldl_or_bit_gen (p := fun u => (allEdges.getD ei 0).testBit u) (g := fun u => p.getD u 0)]
      simp only [Nat.zero_testBit, Bool.false_or]
      by_cases hv : v < 6
      · apply Bool.eq_iff_iff.mpr
        have hm : (⟨v, hv⟩ : Fin 6) ∈ decEdge ei' ↔ (⟨v, hv⟩ : Fin 6) ∈ e1 (decEdge ei) := by rw [hdec]
        rw [mapEqv_mem_iff] at hm
        simp only [decEdge, decEdgeNat, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        rw [hm, List.any_eq_true]
        constructor
        · rintro ⟨u, hu, hcond⟩
          rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hu6 : u < 6 := List.mem_range.mp hu
          have hpu := hp ⟨u, hu6⟩
          have hsig : σ ⟨u, hu6⟩ = ⟨v, hv⟩ := Fin.ext (hpu.symm.trans hcond.2)
          have hsym : σ.symm ⟨v, hv⟩ = ⟨u, hu6⟩ := by rw [← hsig, σ.symm_apply_apply]
          rw [hsym]; exact hcond.1
        · intro hbit
          refine ⟨(σ.symm ⟨v, hv⟩).val, List.mem_range.mpr (σ.symm ⟨v, hv⟩).isLt, ?_⟩
          rw [Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨hbit, ?_⟩
          have := hp (σ.symm ⟨v, hv⟩); simp at this; exact this
      · have h0 : (allEdges.getD ei' 0).testBit v = false :=
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (show allEdges.getD ei' 0 < 2^6 by have := decEdge_lt64 hei'; omega)
            (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hv)))
        rw [h0]; apply Bool.eq_false_iff.mpr; intro h
        rw [List.any_eq_true] at h
        obtain ⟨u, hu, hcond⟩ := h
        rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hpu : p.getD u 0 = (σ ⟨u, List.mem_range.mp hu⟩).val := hp ⟨u, List.mem_range.mp hu⟩
        have hlt6 := (σ ⟨u, List.mem_range.mp hu⟩).isLt
        omega
    have hget : eMap.getD ei 0 = edgeIdx (allEdges.getD ei' 0) := by
      dsimp only [eMap]; rw [getD_map_of_lt _ allEdges 0 0 (by rw [allEdges_len]; exact hei), he'_eq]
    rw [hget, edgeIdx_spec hei']; exact ⟨hei', hdec⟩
  have hmMap_spec : ∀ mi < 15, mMap.getD mi 0 < 15 ∧ decMatch (mMap.getD mi 0) = e2 (decMatch mi) := by
    intro mi hmi
    have hpm : isPM6 (e2 (decMatch mi)) := by
      rw [isPM6_iff_disj]
      obtain ⟨hc, h2, hd⟩ := (isPM6_iff_disj _).mp (decMatch_props hmi).2
      refine ⟨(mapEqv_card e1 _).trans hc, fun e he => ?_, fun e he f hf hne => ?_⟩
      · have he' := (mapEqv_mem_iff e1 _ e).mp he
        have := (mapEqv_card σ (e1.symm e)).trans (h2 _ he')
        change (e1 (e1.symm e)).card = 2 at this
        simpa using this
      · have he' := (mapEqv_mem_iff e1 _ e).mp he
        have hf' := (mapEqv_mem_iff e1 _ f).mp hf
        have := (disjoint_map_iff σ.toEmbedding (e1.symm e) (e1.symm f)).mpr (hd _ he' _ hf' (fun h => hne (e1.symm.injective h)))
        change Disjoint (e1 (e1.symm e)) (e1 (e1.symm f)) at this
        simpa using this
    obtain ⟨mi', hmi', hdec⟩ := exists_decMatch (e2 (decMatch mi)) hpm
    have hm'_eq : (eMap.zipIdx).foldl (fun acc (ei', ei) => if (allMatchings.getD mi 0).testBit ei then acc ||| (1 <<< ei') else acc) 0 =
        allMatchings.getD mi' 0 := by
      apply Nat.eq_of_testBit_eq; intro ej
      change (eMap.zipIdx.foldl (fun acc (x : Nat × Nat) => if (allMatchings.getD mi 0).testBit x.2 then acc ||| (1 <<< x.1) else acc) 0).testBit ej = _
      rw [foldl_or_bit_gen (p := fun x : Nat × Nat => (allMatchings.getD mi 0).testBit x.2) (g := fun x : Nat × Nat => x.1)]
      simp only [Nat.zero_testBit, Bool.false_or]
      by_cases hej : ej < 15
      · apply Bool.eq_iff_iff.mpr
        have hm : decEdge ej ∈ decMatch mi' ↔ decEdge ej ∈ e2 (decMatch mi) := by rw [hdec]
        rw [decMatch, decEdge_mem_decMatchNat hej, mapEqv_mem_iff] at hm
        rw [hm, List.any_eq_true]
        constructor
        · rintro ⟨⟨ej', ei⟩, hmem, hcond⟩
          rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
          dsimp only at hcond
          rcases List.mem_zipIdx hmem with ⟨_, hei, hval⟩
          simp only [Nat.zero_add, Nat.sub_zero] at hei hval
          have hei15 : ei < 15 := by rw [← heMap_len]; exact hei
          have heq : eMap.getD ei 0 = ej := by rw [List.getD_eq_getElem _ _ hei, ← hval, hcond.2]
          have h1 := (heMap_spec ei hei15).2; rw [heq] at h1
          have h2 : e1.symm (decEdge ej) = decEdge ei := by rw [h1, e1.symm_apply_apply]
          rw [h2, decMatch, decEdge_mem_decMatchNat hei15]; exact hcond.1
        · intro hmem
          obtain ⟨ei, hei15, hei_eq⟩ := exists_decEdge (e1.symm (decEdge ej))
            ((mapEqv_card σ.symm _).trans (decEdge_card hej))
          have hbit : (allMatchings.getD mi 0).testBit ei = true := by
            rw [← decEdge_mem_decMatchNat hei15, hei_eq]; exact hmem
          have heMap_eq : eMap.getD ei 0 = ej := by
            have h1 := (heMap_spec ei hei15).2
            rw [hei_eq, e1.apply_symm_apply] at h1
            exact decEdge_inj (heMap_spec ei hei15).1 hej h1
          refine ⟨(eMap[ei]'(by rw [heMap_len]; exact hei15), ei), ?_, ?_⟩
          · have : (eMap.zipIdx)[ei]'(by simp [heMap_len, hei15]) = (eMap[ei]'(by rw [heMap_len]; exact hei15), ei) := by simp
            rw [← this]; exact List.getElem_mem _
          · rw [Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨hbit, ?_⟩
            rw [← List.getD_eq_getElem eMap 0 (by rw [heMap_len]; exact hei15)]; exact heMap_eq
      · have h0 : (allMatchings.getD mi' 0).testBit ej = false :=
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (decMatch_props hmi').1 (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hej)))
        rw [h0]; apply Bool.eq_false_iff.mpr; intro h
        rw [List.any_eq_true] at h
        obtain ⟨⟨ej', ei⟩, hmem, hcond⟩ := h
        rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
        dsimp only at hcond
        rcases List.mem_zipIdx hmem with ⟨_, hei, hval⟩
        simp only [Nat.zero_add, Nat.sub_zero] at hei hval
        have hei15 : ei < 15 := by rw [← heMap_len]; exact hei
        have hlt := (heMap_spec ei hei15).1
        rw [List.getD_eq_getElem _ _ hei, ← hval, hcond.2] at hlt; omega
    have hget : mMap.getD mi 0 = matchIdx (allMatchings.getD mi' 0) := by
      dsimp only [mMap]; rw [getD_map_of_lt _ allMatchings 0 0 (by rw [allMatchings_len]; exact hmi), hm'_eq]
    rw [hget, matchIdx_spec hmi']; exact ⟨hmi', hdec⟩
  refine ⟨by unfold permLabTable; simp [allLabels_len], fun li hli => ?_⟩
  have hlp := decLabel_props hli
  have hm1 := hmMap_spec (allLabels.getD li (0, 0)).1 (by omega)
  have hm2 := hmMap_spec (allLabels.getD li (0, 0)).2 hlp.2.1
  have hel : isEL6 (e3 (decLabel li)) := by
    obtain ⟨hc, hpm, hd⟩ := hlp.2.2
    refine ⟨(mapEqv_card e2 _).trans hc, fun M hM => ?_, fun M hM N hN hne => ?_⟩
    · have hM' := (mapEqv_mem_iff e2 _ M).mp hM
      have hM'' : isPM6 (e2.symm M) := hpm _ hM'
      obtain ⟨mi, hmi, hdec⟩ := exists_decMatch (e2.symm M) hM''
      have : M = decMatch (mMap.getD mi 0) := by rw [(hmMap_spec mi hmi).2, hdec, e2.apply_symm_apply]
      rw [this]; exact (decMatch_props (hmMap_spec mi hmi).1).2
    · have hM' := (mapEqv_mem_iff e2 _ M).mp hM
      have hN' := (mapEqv_mem_iff e2 _ N).mp hN
      have := (disjoint_map_iff e1.toEmbedding (e2.symm M) (e2.symm N)).mpr (hd _ hM' _ hN' (fun h => hne (e2.symm.injective h)))
      change Disjoint (e2 (e2.symm M)) (e2 (e2.symm N)) at this
      simpa using this
  obtain ⟨li', hli', hdec'⟩ := exists_decLabel (e3 (decLabel li)) hel
  have he3_eq : e3 (decLabel li) = {decMatch (mMap.getD (allLabels.getD li (0, 0)).1 0), decMatch (mMap.getD (allLabels.getD li (0, 0)).2 0)} := by
    rw [hm1.2, hm2.2]; ext M
    rw [mapEqv_mem_iff]
    simp only [decLabel, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h) <;> [left; right] <;> exact e2.symm_apply_eq.mp h
    · rintro (rfl | rfl) <;> simp
  have hlp' := decLabel_props hli'
  set r1 := mMap.getD (allLabels.getD li (0, 0)).1 0
  set r2 := mMap.getD (allLabels.getD li (0, 0)).2 0
  have hr1_lt : r1 < 15 := hm1.1
  have hr2_lt : r2 < 15 := hm2.1
  have hr_ne : r1 ≠ r2 := fun h => by
    have h1 : decMatch r1 = decMatch r2 := by rw [h]
    rw [hm1.2, hm2.2] at h1
    have := decMatch_inj (by omega) hlp.2.1 (e2.injective h1); omega
  have hq_eq : (if r1 < r2 then (r1, r2) else (r2, r1)) = allLabels.getD li' (0, 0) := by
    have heq : decLabel li' = {decMatch r1, decMatch r2} := hdec'.trans he3_eq
    have hb1 : (allLabels.getD li' (0, 0)).1 < (allLabels.getD li' (0, 0)).2 := hlp'.1
    have hb2 : (allLabels.getD li' (0, 0)).2 < 15 := hlp'.2.1
    have h1 : decMatch r1 ∈ decLabel li' := by rw [heq]; simp
    have h2 : decMatch r2 ∈ decLabel li' := by rw [heq]; simp
    simp only [decLabel, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with e1' | e1' <;> rcases h2 with e2' | e2'
    · have := decMatch_inj hr1_lt (by omega) e1'; have := decMatch_inj hr2_lt (by omega) e2'; omega
    · have ha := decMatch_inj hr1_lt (by omega) e1'; have hb := decMatch_inj hr2_lt hb2 e2'
      rw [if_pos (by omega)]; exact Prod.ext ha hb
    · have ha := decMatch_inj hr1_lt hb2 e1'; have hb := decMatch_inj hr2_lt (by omega) e2'
      rw [if_neg (by omega)]; exact Prod.ext hb ha
    · have := decMatch_inj hr1_lt hb2 e1'; have := decMatch_inj hr2_lt hb2 e2'; omega
  have hget : (permLabTable p).getD li 0 =
      (allLabels.zipIdx).foldl (fun acc (x, i) => if x == (if r1 < r2 then (r1, r2) else (r2, r1)) then i else acc) 0 := by
    unfold permLabTable
    rw [getD_map_of_lt _ allLabels (0, 0) 0 (by rw [allLabels_len]; exact hli)]
  rw [hget, hq_eq]
  have hfold := foldl_findIdx allLabels (allLabels.getD li' (0, 0)) li' (by rw [allLabels_len]; exact hli') allLabels_nodup
    (by rw [List.getD_eq_getElem _ _ (by rw [allLabels_len]; exact hli'), List.getD_eq_getElem _ _ (by rw [allLabels_len]; exact hli')])
  rw [hfold]; exact ⟨hli', hdec'⟩

-- Completeness of genOF: any valid 1-factor bitmask appears in ofs0Raw (and hence in ofs0)!
lemma genOF_complete :
    ∀ (fuel usedM acc rem : Nat),
      usedM < 2^15 → rem < 2^60 → (acc &&& rem) = 0 →
      (List.range 15).countP (fun m => usedM.testBit m) = 2 * fuel →
      (∀ li < 60, rem.testBit li = true → a0Ordered.contains li = true ∧
        usedM.testBit (allLabels.getD li (0, 0)).1 = true ∧ usedM.testBit (allLabels.getD li (0, 0)).2 = true) →
      (∀ mi < 15, usedM.testBit mi = true →
        ∃! li, li < 60 ∧ rem.testBit li = true ∧ (mi = (allLabels.getD li (0, 0)).1 ∨ mi = (allLabels.getD li (0, 0)).2)) →
      let adj := allowed0.map fun (li, m1, m2) =>
        let (a, b) := if m1 < m2 then (m1, m2) else (m2, m1)
        (li, 1 <<< a, 1 <<< b)
      (acc ||| rem) ∈ genOF adj (fuel + 1) usedM acc := by
  intro fuel
  induction fuel with
  | zero =>
    intro usedM acc rem hu hrem _ hcnt hrem_ok _
    have hu0 : usedM = 0 := by
      apply Nat.eq_of_testBit_eq; intro m; rw [Nat.zero_testBit]
      by_cases hm : m < 15
      · apply Bool.eq_false_iff.mpr; intro ht
        have hpos : 0 < (List.range 15).countP (fun m => usedM.testBit m) :=
          List.countP_pos_iff.mpr ⟨m, List.mem_range.mpr hm, ht⟩
        omega
      · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hm)))
    have hr0 : rem = 0 := by
      apply Nat.eq_of_testBit_eq; intro li; rw [Nat.zero_testBit]
      by_cases hli : li < 60
      · apply Bool.eq_false_iff.mpr; intro ht
        have := (hrem_ok li hli ht).2.1; rw [hu0, Nat.zero_testBit] at this; cases this
      · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hrem (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hli)))
    subst hu0; subst hr0; simp [genOF]
  | succ fuel ih =>
    intro usedM acc rem hu hrem hdisj hcnt hrem_ok hcov
    set adj := allowed0.map fun (li, m1, m2) =>
      let (a, b) := if m1 < m2 then (m1, m2) else (m2, m1)
      (li, 1 <<< a, 1 <<< b)
    have hu_ne : usedM ≠ 0 := by
      intro h0; subst h0
      have : (List.range 15).countP (fun m => (0 : Nat).testBit m) = 0 := by
        rw [List.countP_eq_zero]; intro m _; simp
      omega
    unfold genOF
    simp only [beq_iff_eq, hu_ne, ↓reduceIte, List.mem_flatMap]
    -- Find lowest set bit a of usedM
    have hex_min : ∃ a < 15, usedM.testBit a = true ∧ ∀ j < a, usedM.testBit j = false := by
      have hpos : 0 < (List.range 15).countP (fun m => usedM.testBit m) := by omega
      obtain ⟨m0, hm0, hm0t⟩ := List.countP_pos_iff.mp hpos
      have hm0' : m0 < 15 := List.mem_range.mp hm0
      have haux : ∀ n, (∃ m ≤ n, usedM.testBit m = true) → ∃ a ≤ n, usedM.testBit a = true ∧ ∀ j < a, usedM.testBit j = false := by
        intro n
        induction n with
        | zero => rintro ⟨m, hm, ht⟩; exact ⟨0, le_rfl, by rwa [Nat.le_zero.mp hm] at ht, fun j hj => by omega⟩
        | succ n ihn =>
          intro h
          by_cases hprev : ∃ m ≤ n, usedM.testBit m = true
          · obtain ⟨a, ha, hat, hmin⟩ := ihn hprev; exact ⟨a, by omega, hat, hmin⟩
          · push Not at hprev
            obtain ⟨m, hm, ht⟩ := h
            have hmeq : m = n + 1 := by by_contra hne; exact Bool.eq_false_iff.mp (Bool.eq_false_iff.mpr (hprev m (by omega))) ht
            subst hmeq
            exact ⟨n + 1, le_rfl, ht, fun j hj => Bool.eq_false_iff.mpr (hprev j (by omega))⟩
      obtain ⟨a, ha, hat, hmin⟩ := haux m0 ⟨m0, le_rfl, hm0t⟩
      exact ⟨a, by omega, hat, hmin⟩
    obtain ⟨a, ha15, hat, hamin⟩ := hex_min
    have hubit : usedM ^^^ (usedM &&& (usedM - 1)) = 1 <<< a := by
      have hge : 2^a ≤ usedM := by
        by_contra hlt; have := Nat.testBit_eq_false_of_lt (Nat.lt_of_not_ge hlt); rw [hat] at this; cases this
      have hdvd : 2^a ∣ usedM := by
        have hmod : usedM % 2^a = 0 := by
          apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit, Nat.testBit_mod_two_pow]
          by_cases hj : j < a
          · rw [decide_eq_true hj, Bool.true_and]; exact hamin j hj
          · rw [decide_eq_false hj]; rfl
        exact Nat.dvd_of_mod_eq_zero hmod
      obtain ⟨q, hq⟩ := hdvd
      have hqodd : q % 2 = 1 := by
        have h1 := hat
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos a)] at h1
        have : (1 &&& q) = q % 2 := by rw [Nat.and_comm]; exact Nat.and_one_is_mod q
        rw [this] at h1
        simp only [bne_iff_ne, ne_eq] at h1; omega
      have hsub : ∀ j, (usedM - 1).testBit j = if j < a then true else if j = a then false else usedM.testBit j := by
        intro j
        have heq : usedM - 1 = (2^a - 1) + (q - 1) * 2^a := by
          have h1 : 1 ≤ q := by omega
          have h2 : 1 ≤ 2^a := Nat.two_pow_pos a
          have hmul : q * 2^a = 2^a + (q - 1) * 2^a := by
            cases q with
            | zero => omega
            | succ q' => simp [Nat.succ_mul, Nat.add_comm]
          rw [hq, Nat.mul_comm (2^a) q, hmul]; omega
        have hlt1 : 2^a - 1 < 2^a := by have := Nat.two_pow_pos a; omega
        rw [heq]
        by_cases hj : j < a
        · rw [if_pos hj]
          have hdiv : ((2^a - 1) + (q - 1) * 2^a) % 2^a = 2^a - 1 := by
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt1]
          have := congrArg (fun x => x.testBit j) hdiv
          rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Nat.testBit_two_pow_sub_one, decide_eq_true hj] at this
          exact this
        · rw [if_neg hj]
          have hsh : ((2^a - 1) + (q - 1) * 2^a) / 2^a = q - 1 := by
            rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos a), Nat.div_eq_of_lt hlt1, zero_add]
          have htb : ∀ x, x.testBit j = (x / 2^a).testBit (j - a) := fun x => by
            rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]; congr 1; omega
          rw [htb _, hsh]
          by_cases hja : j = a
          · subst hja; rw [if_pos rfl, Nat.sub_self, Nat.testBit_zero]
            have : (q - 1) % 2 = 0 := by omega
            simp [this]
          · rw [if_neg hja, htb usedM, hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos a)]
            have hq2 : q - 1 = 2 * (q / 2) := by omega
            have hq3 : q = 2 * (q / 2) + 1 := by omega
            have hpos : 0 < j - a := by omega
            cases hm : j - a with
            | zero => omega
            | succ k =>
              rw [Nat.testBit_succ, Nat.testBit_succ]
              have d1 : (q - 1) / 2 = q / 2 := by omega
              rw [d1]
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_xor, Nat.testBit_land, hsub j, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      by_cases hj : j < a
      · rw [if_pos hj, hamin j hj, decide_eq_false (by omega)]; rfl
      · rw [if_neg hj]
        by_cases hja : j = a
        · subst hja; rw [if_pos rfl, hat, decide_eq_true rfl]; rfl
        · rw [if_neg hja, decide_eq_false (Ne.symm hja)]
          cases usedM.testBit j <;> rfl
    obtain ⟨li, ⟨hli60, hrem_li, hinc⟩, huniq⟩ := hcov a ha15 hat
    have hli_ok := hrem_ok li hli60 hrem_li
    have hlp := decLabel_props hli60
    set m1 := (allLabels.getD li (0, 0)).1
    set m2 := (allLabels.getD li (0, 0)).2
    have hm1_eq : m1 = a := by
      rcases hinc with h1 | h2
      · exact h1.symm
      · exfalso; have hlt : m1 < a := h2 ▸ hlp.1
        have := hamin m1 hlt; rw [hli_ok.2.1] at this; cases this
    have hb_gt : a < m2 := hm1_eq ▸ hlp.1
    have hb15 : m2 < 15 := hlp.2.1
    have hbt : usedM.testBit m2 = true := hli_ok.2.2
    have hmem_all0 : (li, (m1, m2)) ∈ allowed0 := by
      have h := decFacts_true; unfold checkDecFacts at h
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at h
      have h1 := h.1.1.1.1.2 li hli60
      simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem, hli_ok.1] at h1
      rcases h1 with hc | hm; cases hc; exact hm
    refine ⟨(li, 1 <<< a, 1 <<< m2), ?_, ?_⟩
    · apply List.mem_map.mpr
      refine ⟨(li, m1, m2), hmem_all0, ?_⟩
      simp [hm1_eq, hb_gt]
    · have hand_b2 : (usedM &&& (1 <<< m2)) ≠ 0 := fun h0 => by
        have h1 := congrArg (fun x => x.testBit m2) h0
        rw [Nat.testBit_land, Nat.zero_testBit, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true rfl, hbt] at h1
        cases h1
      have hcond_b : ((1 <<< a == (usedM ^^^ (usedM &&& (usedM - 1)))) && ((usedM &&& (1 <<< m2)) != 0)) = true := by
        rw [hubit, beq_self_eq_true, Bool.true_and, bne_iff_ne]; exact hand_b2
      rw [if_pos hcond_b]
      set usedM' := usedM ^^^ (1 <<< a) ^^^ (1 <<< m2)
      set acc' := acc ||| (1 <<< li)
      set rem' := rem ^^^ (1 <<< li)
      have heq_or : acc' ||| rem' = acc ||| rem := by
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_lor, Nat.testBit_lor, Nat.testBit_lor, Nat.testBit_xor,
            Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        by_cases hj : li = j
        · subst hj; rw [decide_eq_true rfl, hrem_li]; simp
        · rw [decide_eq_false hj]; simp
      rw [← heq_or]
      have hu'_tb : ∀ m, usedM'.testBit m = if m = a ∨ m = m2 then false else usedM.testBit m := fun m => by
        change (usedM ^^^ (1 <<< a) ^^^ (1 <<< m2)).testBit m = _
        rw [Nat.testBit_xor, Nat.testBit_xor, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul,
            Nat.testBit_two_pow, Nat.testBit_two_pow]
        by_cases h1 : m = a
        · rw [h1, if_pos (Or.inl rfl), hat, decide_eq_true rfl, decide_eq_false (by omega)]; rfl
        · by_cases h2 : m = m2
          · rw [h2, if_pos (Or.inr rfl), hbt, decide_eq_false (by omega), decide_eq_true rfl]; rfl
          · rw [if_neg (fun h => h.elim h1 h2), decide_eq_false (Ne.symm h1), decide_eq_false (Ne.symm h2)]
            simp
      have hu'_lt : usedM' < 2^15 := lt_two_pow_of_testBit fun j hj => by
        rw [hu'_tb j]; split_ifs
        · rfl
        · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega) hj))
      have hrem'_tb : ∀ j, rem'.testBit j = if j = li then false else rem.testBit j := fun j => by
        change (rem ^^^ (1 <<< li)).testBit j = _
        rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        by_cases hj : j = li
        · rw [hj, if_pos rfl, hrem_li, decide_eq_true rfl]; rfl
        · rw [if_neg hj, decide_eq_false (Ne.symm hj), Bool.xor_false]
      have hrem'_lt : rem' < 2^60 := lt_two_pow_of_testBit fun j hj => by
        rw [hrem'_tb j]; split_ifs
        · rfl
        · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hrem (Nat.pow_le_pow_right (by omega) hj))
      have hdisj' : acc' &&& rem' = 0 := by
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.zero_testBit, Nat.testBit_land, hrem'_tb j]
        by_cases hj : j = li
        · rw [if_pos hj, Bool.and_false]
        · rw [if_neg hj]
          dsimp only [acc']
          rw [Nat.testBit_lor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_false (Ne.symm hj), Bool.or_false]
          have := congrArg (fun x => x.testBit j) hdisj
          rwa [Nat.testBit_land, Nat.zero_testBit] at this
      have hcnt' : (List.range 15).countP (fun m => usedM'.testBit m) = 2 * fuel := by
        have hdrop : ∀ (l : List Nat) (x y : Nat) (p q : Nat → Bool), l.Nodup → x ∈ l → y ∈ l → x ≠ y →
            p x = true → p y = true → (∀ m, q m = if m = x ∨ m = y then false else p m) →
            l.countP q + 2 = l.countP p := by
          intro l x y p q hnd hx hy hne hpx hpy hq
          have hstep : ∀ (x0 : Nat) (p0 q0 : Nat → Bool), x0 ∈ l → p0 x0 = true →
              (∀ m, q0 m = if m = x0 then false else p0 m) → l.countP q0 + 1 = l.countP p0 := by
            intro x0 p0 q0 hx0 hpx0 hq0
            clear hq hpy hpx hne hy hx y x q p
            induction l with
            | nil => cases hx0
            | cons u us ihu =>
              rcases List.nodup_cons.mp hnd with ⟨hu_ni, hnd'⟩
              simp only [List.countP_cons, hq0 u]
              rcases List.mem_cons.mp hx0 with rfl | hx0'
              · have hsame : us.countP q0 = us.countP p0 := List.countP_congr fun m hm => by
                  have hne' : m ≠ x0 := fun h => hu_ni (h ▸ hm)
                  simp [hq0 m, hne']
                rw [if_pos rfl, hpx0, hsame]; simp
              · have hne' : u ≠ x0 := fun h => hu_ni (h ▸ hx0')
                rw [if_neg hne']
                have := ihu hnd' hx0'; omega
          let p1 : Nat → Bool := fun m => if m = x then false else p m
          have s1 := hstep x p p1 hx hpx (fun _ => rfl)
          have s2 := hstep y p1 q hy (by simp [p1, Ne.symm hne, hpy]) (fun m => by
            rw [hq m]; dsimp only [p1]; by_cases h1 : m = x <;> by_cases h2 : m = y <;> simp [h1, h2])
          omega
        have := hdrop (List.range 15) a m2 (fun m => usedM.testBit m) (fun m => usedM'.testBit m)
          List.nodup_range (List.mem_range.mpr ha15) (List.mem_range.mpr hb15) (by omega) hat hbt hu'_tb
        omega
      have hrem'_ok : ∀ j < 60, rem'.testBit j = true → a0Ordered.contains j = true ∧
          usedM'.testBit (allLabels.getD j (0, 0)).1 = true ∧ usedM'.testBit (allLabels.getD j (0, 0)).2 = true := by
        intro j hj60 hjbit
        rw [hrem'_tb j] at hjbit
        by_cases hjeq : j = li
        · subst hjeq; simp at hjbit
        · rw [if_neg hjeq] at hjbit
          have hj_ok := hrem_ok j hj60 hjbit
          have h1ne : (allLabels.getD j (0, 0)).1 ≠ a ∧ (allLabels.getD j (0, 0)).1 ≠ m2 := by
            constructor <;> intro heq
            · have := huniq j ⟨hj60, hjbit, Or.inl heq.symm⟩; exact hjeq this
            · obtain ⟨l0, _, h0u⟩ := hcov m2 hb15 hbt
              have e1 := h0u li ⟨hli60, hrem_li, Or.inr rfl⟩
              have e2 := h0u j ⟨hj60, hjbit, Or.inl heq.symm⟩
              exact hjeq (e2.trans e1.symm)
          have h2ne : (allLabels.getD j (0, 0)).2 ≠ a ∧ (allLabels.getD j (0, 0)).2 ≠ m2 := by
            constructor <;> intro heq
            · have := huniq j ⟨hj60, hjbit, Or.inr heq.symm⟩; exact hjeq this
            · obtain ⟨l0, _, h0u⟩ := hcov m2 hb15 hbt
              have e1 := h0u li ⟨hli60, hrem_li, Or.inr rfl⟩
              have e2 := h0u j ⟨hj60, hjbit, Or.inr heq.symm⟩
              exact hjeq (e2.trans e1.symm)
          refine ⟨hj_ok.1, ?_, ?_⟩
          · rw [hu'_tb, if_neg (fun h => h.elim h1ne.1 h1ne.2)]; exact hj_ok.2.1
          · rw [hu'_tb, if_neg (fun h => h.elim h2ne.1 h2ne.2)]; exact hj_ok.2.2
      have hcov' : ∀ mi < 15, usedM'.testBit mi = true →
          ∃! j, j < 60 ∧ rem'.testBit j = true ∧ (mi = (allLabels.getD j (0, 0)).1 ∨ mi = (allLabels.getD j (0, 0)).2) := by
        intro mi hmi15 hmit
        rw [hu'_tb mi] at hmit
        by_cases hma : mi = a ∨ mi = m2
        · rw [if_pos hma] at hmit; cases hmit
        · rw [if_neg hma] at hmit
          obtain ⟨j, ⟨hj60, hjbit, hjinc⟩, hju⟩ := hcov mi hmi15 hmit
          have hjne : j ≠ li := by
            rintro rfl; rcases hjinc with h1 | h2
            · exact hma (Or.inl (h1.trans hm1_eq))
            · exact hma (Or.inr h2)
          refine ⟨j, ⟨hj60, by rw [hrem'_tb j, if_neg hjne]; exact hjbit, hjinc⟩, ?_⟩
          rintro j' ⟨hj'60, hj'bit, hj'inc⟩
          rw [hrem'_tb j'] at hj'bit
          by_cases hj'eq : j' = li
          · subst hj'eq; simp at hj'bit
          · rw [if_neg hj'eq] at hj'bit
            exact hju j' ⟨hj'60, hj'bit, hj'inc⟩
      exact ih usedM' acc' rem' hu'_lt hrem'_lt hdisj' hcnt' hrem'_ok hcov'

-- Functoriality of mapEqv and permCover6
lemma mapEqv_trans {α : Type} [DecidableEq α] (e1 e2 : α ≃ α) (S : Finset α) :
    mapEqv e2 (mapEqv e1 S) = mapEqv (e1.trans e2) S := by
  ext x; simp only [mapEqv_mem_iff]; rfl

lemma mapEqv_symm_eq {α : Type} [DecidableEq α] (e : α ≃ α) (S : Finset α) :
    (mapEqv e).symm S = mapEqv e.symm S := rfl

def permE6 (σ : Equiv.Perm (Fin 6)) (e : E6) : E6 :=
  ⟨(mapEqv σ).symm e.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mapEqv_symm_card σ e.val).trans (Finset.mem_powersetCard.mp e.2).2⟩⟩

lemma permCover6_mul (σ₁ σ₂ : Equiv.Perm (Fin 6)) (cov : Cover6) :
    permCover6 σ₁ (permCover6 σ₂ cov) = permCover6 (σ₁ * σ₂) cov := by
  have h1 : ∀ S : Finset (Fin 6), mapEqv σ₂.symm (mapEqv σ₁.symm S) = mapEqv (σ₁ * σ₂).symm S := fun S => by
    rw [mapEqv_trans]; rfl
  have h3 : ∀ C : Finset (Finset (Finset (Fin 6))),
      mapEqv (mapEqv (mapEqv σ₂.symm)) (mapEqv (mapEqv (mapEqv σ₁.symm)) C) =
      mapEqv (mapEqv (mapEqv (σ₁ * σ₂).symm)) C := fun C => by
    ext M; simp only [mapEqv_mem_iff]
    change (mapEqv (mapEqv σ₁)) ((mapEqv (mapEqv σ₂)) M) ∈ C ↔ (mapEqv (mapEqv (σ₁ * σ₂))) M ∈ C
    have : (mapEqv (mapEqv σ₁)) ((mapEqv (mapEqv σ₂)) M) = (mapEqv (mapEqv (σ₁ * σ₂))) M := by
      ext e; simp only [mapEqv_mem_iff]; change (mapEqv σ₂.symm) ((mapEqv σ₁.symm) e) ∈ M ↔ (mapEqv (σ₁ * σ₂).symm) e ∈ M
      rw [h1]
    rw [this]
  cases cov with | mk stars _ _ _ =>
  simp only [permCover6, Cover6.mk.injEq]
  funext e i; ext C
  simp only [mapEqv_mem_iff]
  change (mapEqv (mapEqv (mapEqv σ₂.symm))) ((mapEqv (mapEqv (mapEqv σ₁.symm))) C) ∈ stars (permE6 σ₂ (permE6 σ₁ e)) i ↔
    (mapEqv (mapEqv (mapEqv (σ₁ * σ₂).symm))) C ∈ stars (permE6 (σ₁ * σ₂) e) i
  have heeq : permE6 σ₂ (permE6 σ₁ e) = permE6 (σ₁ * σ₂) e := Subtype.ext (h1 e.val)
  rw [h3, heeq]

-- Extract the 6-factor cover at edge 0 from any Cover6!
def e0Sub : E6 := ⟨decEdge 0, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, decEdge_card (by omega)⟩⟩

noncomputable def starMask (cov : Cover6) (i : Fin 6) : Nat :=
  (Finset.univ.filter fun li : Fin 60 => decLabel li.val ∈ cov.stars e0Sub i).sum fun li => 1 <<< li.val

lemma add_eq_or_of_and_zero : ∀ x y : Nat, (x &&& y) = 0 → x + y = x ||| y := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro y h
    by_cases hx : x = 0
    · subst hx; simp
    · have hhalf : (x / 2) &&& (y / 2) = 0 := by
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.zero_testBit, Nat.testBit_land, ← Nat.testBit_succ, ← Nat.testBit_succ, ← Nat.testBit_land, h]
        exact Nat.zero_testBit _
      have hrec := ih (x / 2) (Nat.div_lt_self (by omega) (by omega)) (y / 2) hhalf
      have hbit0 : ¬ (x % 2 = 1 ∧ y % 2 = 1) := by
        rintro ⟨hx1, hy1⟩
        have hb := congrArg (fun z => z.testBit 0) h
        rw [Nat.testBit_land, Nat.zero_testBit, Nat.testBit_zero, Nat.testBit_zero, hx1, hy1] at hb
        cases hb
      apply Nat.eq_of_testBit_eq; intro j
      cases j with
      | zero =>
        rw [Nat.testBit_lor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
        have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
        have hy2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
        rcases hx2 with h1 | h1 <;> rcases hy2 with h2 | h2
        · have : (x + y) % 2 = 0 := by omega
          simp [h1, h2, this]
        · have : (x + y) % 2 = 1 := by omega
          simp [h1, h2, this]
        · have : (x + y) % 2 = 1 := by omega
          simp [h1, h2, this]
        · exact absurd ⟨h1, h2⟩ hbit0
      | succ k =>
        rw [Nat.testBit_lor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, ← Nat.testBit_lor, ← hrec]
        have hxy : (x + y) / 2 = x / 2 + y / 2 := by omega
        rw [hxy]

lemma testBit_sum_pow2 (S : Finset (Fin 60)) : ∀ li : Nat,
    (S.sum fun x : Fin 60 => 1 <<< x.val).testBit li =
      if h : li < 60 then decide (⟨li, h⟩ ∈ S) else false := by
  induction S using Finset.induction_on with
  | empty => intro li; simp
  | insert a s ha ih =>
    intro li
    rw [Finset.sum_insert ha]
    have hdisj : ((1 <<< a.val) &&& (s.sum fun x : Fin 60 => 1 <<< x.val)) = 0 := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.zero_testBit, Nat.testBit_land, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, ih j]
      by_cases hj : a.val = j
      · subst hj; rw [decide_eq_true rfl, dif_pos a.isLt]; simp [ha]
      · rw [decide_eq_false hj]; rfl
    rw [add_eq_or_of_and_zero _ _ hdisj, Nat.testBit_lor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, ih li]
    by_cases hli : li < 60
    · rw [dif_pos hli, dif_pos hli]
      by_cases heq : a.val = li
      · have : (⟨li, hli⟩ : Fin 60) = a := Fin.ext heq.symm
        simp [heq, this]
      · have : (⟨li, hli⟩ : Fin 60) ≠ a := fun h => heq (congrArg Fin.val h).symm
        simp [heq, this]
    · rw [dif_neg hli, dif_neg hli, decide_eq_false (by omega)]; rfl

lemma testBit_starMask (cov : Cover6) (i : Fin 6) (li : Nat) :
    (starMask cov i).testBit li =
      if _ : li < 60 then decide (decLabel li ∈ cov.stars e0Sub i) else false := by
  unfold starMask; rw [testBit_sum_pow2]; split_ifs <;> simp

lemma starMask_mem_ofs0 (cov : Cover6) (i : Fin 6) : ∃ fi < 344, ofs0.getD fi 0 = starMask cov i := by
  have hlt : starMask cov i < 2^60 := lt_two_pow_of_testBit fun j hj => by
    rw [testBit_starMask, dif_neg (by omega)]
  have hrm := decFacts_true; unfold checkDecFacts at hrm
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at hrm
  set reqMask := req0.foldl (fun a m => a ||| (1 <<< m)) 0
  have hrm_tb : ∀ mi < 15, reqMask.testBit mi = !(allMatchings.getD mi 0).testBit 0 := hrm.1.1.2
  have hrm_lt : reqMask < 2^15 := by simpa [Nat.shiftLeft_eq] using hrm.1.2
  have hrm_cnt : (List.range 15).countP (fun mi => reqMask.testBit mi) = 12 := hrm.2
  have ha0_iff : ∀ li < 60, a0Ordered.contains li =
      (!(allMatchings.getD (allLabels.getD li (0, 0)).1 0).testBit 0 &&
       !(allMatchings.getD (allLabels.getD li (0, 0)).2 0).testBit 0) := hrm.1.1.1.1.1.2
  have hrem_ok : ∀ li < 60, (starMask cov i).testBit li = true → a0Ordered.contains li = true ∧
      reqMask.testBit (allLabels.getD li (0, 0)).1 = true ∧ reqMask.testBit (allLabels.getD li (0, 0)).2 = true := by
    intro li hli hbit
    rw [testBit_starMask, dif_pos hli, decide_eq_true_eq] at hbit
    have hok := (cov.mem_ok e0Sub i (decLabel li) hbit).2
    have hlp := decLabel_props hli
    have h1 : (allMatchings.getD (allLabels.getD li (0, 0)).1 0).testBit 0 = false := by
      apply Bool.eq_false_iff.mpr; intro ht
      exact hok (decMatch (allLabels.getD li (0, 0)).1) ((decMatch_mem_decLabel (by omega) hli).mpr (Or.inl rfl))
        ((decEdge_mem_decMatchNat (by omega)).mpr ht)
    have h2 : (allMatchings.getD (allLabels.getD li (0, 0)).2 0).testBit 0 = false := by
      apply Bool.eq_false_iff.mpr; intro ht
      exact hok (decMatch (allLabels.getD li (0, 0)).2) ((decMatch_mem_decLabel hlp.2.1 hli).mpr (Or.inr rfl))
        ((decEdge_mem_decMatchNat (by omega)).mpr ht)
    refine ⟨?_, ?_, ?_⟩
    · rw [ha0_iff li hli, h1, h2]; rfl
    · rw [hrm_tb _ (by omega), h1]; rfl
    · rw [hrm_tb _ hlp.2.1, h2]; rfl
  have hcov : ∀ mi < 15, reqMask.testBit mi = true →
      ∃! li, li < 60 ∧ (starMask cov i).testBit li = true ∧
        (mi = (allLabels.getD li (0, 0)).1 ∨ mi = (allLabels.getD li (0, 0)).2) := by
    intro mi hmi hreq
    rw [hrm_tb mi hmi, Bool.not_eq_true'] at hreq
    have hav : e0Sub.val ∉ decMatch mi := fun hmem => by
      have := (decEdge_mem_decMatchNat (by omega)).mp hmem; rw [hreq] at this; cases this
    obtain ⟨C, ⟨hCs, hMC⟩, hu⟩ := cov.match_u e0Sub i (decMatch mi) (decMatch_props hmi).2 hav
    have hCel := (cov.mem_ok e0Sub i C hCs).1
    obtain ⟨li, hli, rfl⟩ := exists_decLabel C hCel
    refine ⟨li, ⟨hli, by rw [testBit_starMask, dif_pos hli, decide_eq_true_eq]; exact hCs,
      (decMatch_mem_decLabel hmi hli).mp hMC⟩, ?_⟩
    rintro li' ⟨hli', hbit', hinc'⟩
    rw [testBit_starMask, dif_pos hli', decide_eq_true_eq] at hbit'
    exact decLabel_inj hli' hli (hu (decLabel li') ⟨hbit', (decMatch_mem_decLabel hmi hli').mpr hinc'⟩)
  have hmem_raw : starMask cov i ∈ ofs0Raw := by
    have hgen := genOF_complete 6 reqMask 0 (starMask cov i) hrm_lt hlt (by simp) (by omega) hrem_ok hcov
    simpa [ofs0Raw, reqMask] using hgen
  have hmem_ofs : starMask cov i ∈ ofs0 := ofs0Raw_sub_ofs0 hmem_raw
  obtain ⟨fi, hfi, hget⟩ := mem_iff_getD.mp hmem_ofs
  exact ⟨fi, by rw [← ofs0_len]; exact hfi, hget⟩

noncomputable def rawF0 (cov : Cover6) (i : Fin 6) : Nat :=
  Classical.choose (starMask_mem_ofs0 cov i)

lemma rawF0_spec (cov : Cover6) (i : Fin 6) :
    rawF0 cov i < 344 ∧ ofs0.getD (rawF0 cov i) 0 = starMask cov i :=
  Classical.choose_spec (starMask_mem_ofs0 cov i)

lemma rawF0_cover (cov : Cover6) {li : Nat} (hli : li < 60) (ha0 : a0Ordered.contains li = true) :
    ∃! i : Fin 6, (ofs0.getD (rawF0 cov i) 0).testBit li = true := by
  have hrm := decFacts_true; unfold checkDecFacts at hrm
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at hrm
  have ha0_iff := hrm.1.1.1.1.1.2 li hli
  rw [ha0] at ha0_iff
  have h12 := Bool.and_eq_true _ _ |>.mp ha0_iff.symm
  have hav : ∀ M ∈ decLabel li, e0Sub.val ∉ M := by
    intro M hM heM
    unfold decLabel at hM; simp only [Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl
    · have := (decEdge_mem_decMatchNat (by omega)).mp heM; rw [this] at h12; cases h12.1
    · have := (decEdge_mem_decMatchNat (by omega)).mp heM; rw [this] at h12; cases h12.2
  obtain ⟨i, hi, hu⟩ := cov.part_u e0Sub (decLabel li) (decLabel_props hli).2.2 hav
  refine ⟨i, ?_, fun j hj => ?_⟩
  · dsimp only; rw [(rawF0_spec cov i).2, testBit_starMask, dif_pos hli, decide_eq_true_eq]; exact hi
  · dsimp only at hj; rw [(rawF0_spec cov j).2, testBit_starMask, dif_pos hli, decide_eq_true_eq] at hj; exact hu j hj

lemma rawF0_bucket_exists (cov : Cover6) (k : Fin 6) :
    ∃! i : Fin 6, fiToLB (rawF0 cov i) / 64 = k.val := by
  have hrm := decFacts_true; unfold checkDecFacts at hrm
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at hrm
  have hv_mem : a0Ordered.contains (v0EOrdered.getD k.val 0) = true := hrm.1.1.1.2 k.val k.isLt
  have hv60 : v0EOrdered.getD k.val 0 < 60 := by
    rw [List.contains_iff_mem] at hv_mem
    obtain ⟨p, hp, hpeq⟩ := mem_iff_getD.mp hv_mem
    rw [← hpeq]; exact (a0Ordered_props (by rw [← a0Ordered_len]; exact hp)).1
  obtain ⟨i, hi, hu⟩ := rawF0_cover cov hv60 hv_mem
  have hiff : ∀ j : Fin 6, (ofs0.getD (rawF0 cov j) 0).testBit (v0EOrdered.getD k.val 0) = true ↔
      fiToLB (rawF0 cov j) / 64 = k.val := fun j => by
    rw [(ofs0_props (rawF0_spec cov j).1).2.2.2 k.val k.isLt, beq_iff_eq]
  exact ⟨i, (hiff i).mp hi, fun j hj => hu j ((hiff j).mpr hj)⟩

noncomputable def bucketF0 (cov : Cover6) (k : Fin 6) : Nat :=
  rawF0 cov (Classical.choose (rawF0_bucket_exists cov k))

lemma bucketF0_eq_rawF0 (cov : Cover6) :
    (∀ k : Fin 6, ∃ i : Fin 6, bucketF0 cov k = rawF0 cov i) ∧
    (∀ i : Fin 6, ∃ k : Fin 6, bucketF0 cov k = rawF0 cov i) := by
  refine ⟨fun k => ⟨_, rfl⟩, fun i => ?_⟩
  have hlt := (fiToLB_spec (rawF0_spec cov i).1).2.2.1
  let k : Fin 6 := ⟨fiToLB (rawF0 cov i) / 64, hlt⟩
  have hu := (Classical.choose_spec (rawF0_bucket_exists cov k)).2 i rfl
  exact ⟨k, by unfold bucketF0; rw [hu]⟩

lemma bucketF0_valid (cov : Cover6) : ValidOF (bucketF0 cov) := by
  refine ⟨fun k => (rawF0_spec cov _).1, fun k => (Classical.choose_spec (rawF0_bucket_exists cov k)).1, ?_, ?_⟩
  · intro k1 k2 hne
    unfold bucketF0
    rw [testBit_disjTab384 (rawF0_spec cov _).1 (rawF0_spec cov _).1]
    intro li hli h1
    apply Bool.eq_false_iff.mpr; intro h2
    have ha0 := (ofs0_props (rawF0_spec cov _).1).2.2.1 li hli h1
    obtain ⟨i0, _, hu⟩ := rawF0_cover cov hli ha0
    have e1 := hu _ h1
    have e2 := hu _ h2
    have hsame : Classical.choose (rawF0_bucket_exists cov k1) = Classical.choose (rawF0_bucket_exists cov k2) :=
      e1.trans e2.symm
    have b1 := (Classical.choose_spec (rawF0_bucket_exists cov k1)).1
    have b2 := (Classical.choose_spec (rawF0_bucket_exists cov k2)).1
    change fiToLB (rawF0 cov (Classical.choose (rawF0_bucket_exists cov k1))) / 64 = k1.val at b1
    rw [hsame] at b1
    exact hne (Fin.ext (b1.symm.trans b2))
  · intro p hp
    have ha0 : a0Ordered.contains (a0Ordered.getD p 0) = true := by
      rw [List.contains_iff_mem]
      exact mem_iff_getD.mpr ⟨p, by rw [a0Ordered_len]; exact hp, rfl⟩
    obtain ⟨i, hi, _⟩ := rawF0_cover cov (a0Ordered_props hp).1 ha0
    obtain ⟨k, hk⟩ := (bucketF0_eq_rawF0 cov).2 i
    refine ⟨k, ?_⟩
    rw [hk, testBit_ptMaskTab384 (rawF0_spec cov i).1 hp]
    exact hi

-- Equivariance of bucketF0 under ANY σ fixing edge 0!
lemma applyLabPack_spec {p : List Nat} {σ : Equiv.Perm (Fin 6)} (hp : MatchesPerm p σ)
    {f : Nat} (hf : f < 2^60) (hcnt : (List.range 60).countP (fun b => f.testBit b) ≤ 7) (lj : Nat) :
    (applyLabPack (packDC 6 7 (permLabTable p)) f).testBit lj = true ↔
      ∃ li < 60, f.testBit li = true ∧ (permLabTable p).getD li 0 = lj := by
  have hpt := decLabel_permLabTable hp
  have hpack : ∀ li < 60, ((packDC 6 7 (permLabTable p) >>> (6 * li)) &&& 63) = (permLabTable p).getD li 0 := fun li hli => by
    have h63 : (63 : Nat) = (1 <<< 6) - 1 := rfl
    rw [h63]
    exact packDC_getD_mask (by omega) (by rw [hpt.1]; norm_num)
      (fun x hx => by
        obtain ⟨j, hj, rfl⟩ := mem_iff_getD.mp hx
        have := (hpt.2 j (by rw [← hpt.1]; exact hj)).1; omega)
      (by rw [hpt.1]; exact hli)
  unfold applyLabPack
  have hbits := bitsOf60_spec 7 f [] hf hcnt (by simp) List.nodup_nil
  have hfold : ∀ (l : List Nat) (init : Nat),
      (l.foldl (fun acc li => acc ||| (1 <<< ((packDC 6 7 (permLabTable p) >>> (6 * li)) &&& 63))) init).testBit lj =
      (init.testBit lj || l.any (fun li => decide (((packDC 6 7 (permLabTable p) >>> (6 * li)) &&& 63) = lj))) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a as ih =>
      intro init
      rw [List.foldl_cons, ih, List.any_cons, Nat.testBit_lor, Nat.shiftLeft_eq, one_mul,
          Nat.testBit_two_pow, Bool.or_assoc]
  rw [hfold, Nat.zero_testBit, Bool.false_or, List.any_eq_true]
  constructor
  · rintro ⟨li, hmem, heq⟩
    rw [decide_eq_true_eq] at heq
    have hfb : f.testBit li = true := by rcases (hbits.2 li).mp hmem with h0 | h0; cases h0; exact h0
    have hli60 : li < 60 := by
      by_contra hge; have := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hf (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge))); rw [hfb] at this; cases this
    rw [hpack li hli60] at heq
    exact ⟨li, hli60, hfb, heq⟩
  · rintro ⟨li, hli60, hfb, heq⟩
    refine ⟨li, (hbits.2 li).mpr (Or.inr hfb), ?_⟩
    rw [decide_eq_true_eq, hpack li hli60]; exact heq

lemma permCover6_stab_starMask {p : List Nat} {σ : Equiv.Perm (Fin 6)} (hp : MatchesPerm p σ)
    (hfix : mapEqv σ (decEdge 0) = decEdge 0) (cov : Cover6) (i : Fin 6) :
    starMask (permCover6 σ cov) i = applyLabPack (packDC 6 7 (permLabTable p)) (starMask cov i) := by
  have hpt := decLabel_permLabTable hp
  have hpe : permE6 σ e0Sub = e0Sub := by
    apply Subtype.ext; change (mapEqv σ).symm (decEdge 0) = decEdge 0
    exact (mapEqv σ).symm_apply_eq.mpr hfix.symm
  have hfi := rawF0_spec cov i
  have hlt : starMask cov i < 2^60 := hfi.2 ▸ (ofs0_props hfi.1).1
  have hcnt : (List.range 60).countP (fun b => (starMask cov i).testBit b) ≤ 7 := by
    rw [← hfi.2, (ofs0_props hfi.1).2.1]; omega
  apply Nat.eq_of_testBit_eq; intro lj
  apply Bool.eq_iff_iff.mpr
  rw [applyLabPack_spec hp hlt hcnt lj]
  by_cases hlj : lj < 60
  · rw [testBit_starMask, dif_pos hlj, decide_eq_true_eq]
    change decLabel lj ∈ mapEqv (mapEqv (mapEqv (mapEqv σ))) (cov.stars (permE6 σ e0Sub) i) ↔ _
    rw [hpe, mapEqv_mem_iff]
    constructor
    · intro hmem
      have hC := (cov.mem_ok e0Sub i _ hmem).1
      obtain ⟨li, hli, hdec⟩ := exists_decLabel _ hC
      refine ⟨li, hli, ?_, ?_⟩
      · rw [testBit_starMask, dif_pos hli, decide_eq_true_eq, hdec]; exact hmem
      · have h1 := (hpt.2 li hli).2
        rw [hdec, (mapEqv (mapEqv (mapEqv σ))).apply_symm_apply] at h1
        exact decLabel_inj (hpt.2 li hli).1 hlj h1
    · rintro ⟨li, hli, hbit, heq⟩
      rw [testBit_starMask, dif_pos hli, decide_eq_true_eq] at hbit
      have h1 := (hpt.2 li hli).2
      rw [heq] at h1
      have h2 : (mapEqv (mapEqv (mapEqv σ))).symm (decLabel lj) = decLabel li := by
        rw [h1, (mapEqv (mapEqv (mapEqv σ))).symm_apply_apply]
      rw [h2]; exact hbit
  · rw [testBit_starMask, dif_neg hlj]
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro li hli _ heq; have := (hpt.2 li hli).1; omega

lemma bucketF0_stab_act {p : List Nat} {σ : Equiv.Perm (Fin 6)} (hp : MatchesPerm p σ)
    (hfix : mapEqv σ (decEdge 0) = decEdge 0) (cov : Cover6) (fi : Nat) :
    (∃ k : Fin 6, bucketF0 (permCover6 σ cov) k = fi) ↔
    (∃ k' : Fin 6, ofs0IdxPack bl0Tab (applyLabPack (packDC 6 7 (permLabTable p)) ((ofs0Tab >>> (60 * bucketF0 cov k')) &&& mask60)) = fi) := by
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨i, hi⟩ := (bucketF0_eq_rawF0 (permCover6 σ cov)).1 k
    obtain ⟨k', hk'⟩ := (bucketF0_eq_rawF0 cov).2 i
    refine ⟨k', ?_⟩
    rw [hk', ofs0Tab_getD (rawF0_spec cov i).1, (rawF0_spec cov i).2,
        ← permCover6_stab_starMask hp hfix cov i, ← (rawF0_spec (permCover6 σ cov) i).2,
        ofs0IdxPack_spec (rawF0_spec (permCover6 σ cov) i).1, hi]
  · rintro ⟨k', rfl⟩
    obtain ⟨i, hi⟩ := (bucketF0_eq_rawF0 cov).1 k'
    obtain ⟨k, hk⟩ := (bucketF0_eq_rawF0 (permCover6 σ cov)).2 i
    refine ⟨k, ?_⟩
    rw [hi, ofs0Tab_getD (rawF0_spec cov i).1, (rawF0_spec cov i).2,
        ← permCover6_stab_starMask hp hfix cov i, ← (rawF0_spec (permCover6 σ cov) i).2,
        ofs0IdxPack_spec (rawF0_spec (permCover6 σ cov) i).1, hk]

-- Concrete 3-cycle ρ = (0 2 4)(1 3 5) and compat theorems for (F0, F9, F14)!
def rhoFn (u : Fin 6) : Fin 6 := ⟨(u.val + 2) % 6, Nat.mod_lt _ (by omega)⟩
def rhoInvFn (u : Fin 6) : Fin 6 := ⟨(u.val + 4) % 6, Nat.mod_lt _ (by omega)⟩

def rhoPerm : Equiv.Perm (Fin 6) :=
  ⟨rhoFn, rhoInvFn, fun u => by fin_cases u <;> rfl, fun u => by fin_cases u <;> rfl⟩

lemma rhoPerm_matches : MatchesPerm [2, 3, 4, 5, 0, 1] rhoPerm := fun u => by fin_cases u <;> rfl

lemma rhoPerm_cube : rhoPerm * rhoPerm * rhoPerm = 1 := by
  ext u; fin_cases u <;> rfl

lemma rhoPerm_inv_eq_sq : rhoPerm⁻¹ = rhoPerm * rhoPerm := by
  ext u; fin_cases u <;> rfl

lemma rhoPerm_sq_eq_inv : rhoPerm * rhoPerm = rhoPerm⁻¹ := rhoPerm_inv_eq_sq.symm

lemma rhoPerm_inv_sq : rhoPerm⁻¹ * rhoPerm⁻¹ = rhoPerm := by
  ext u; fin_cases u <;> rfl

lemma decLabel_rhoLab {li : Nat} (hli : li < 60) :
    decLabel (rhoLab.getD li 0) = mapEqv (mapEqv (mapEqv rhoPerm)) (decLabel li) :=
  ((decLabel_permLabTable rhoPerm_matches).2 li hli).2

lemma decLabel_rhoInv {li : Nat} (hli : li < 60) :
    decLabel (rhoInv li) = mapEqv (mapEqv (mapEqv rhoPerm⁻¹)) (decLabel li) := by
  unfold rhoInv
  have h1 := (rhoLab_props hli).1
  rw [decLabel_rhoLab h1, decLabel_rhoLab hli]
  have h3 : ∀ C : Finset (Finset (Finset (Fin 6))),
      mapEqv (mapEqv (mapEqv rhoPerm)) (mapEqv (mapEqv (mapEqv rhoPerm)) C) =
      mapEqv (mapEqv (mapEqv (rhoPerm * rhoPerm))) C := fun C => by
    ext M; simp only [mapEqv_mem_iff]
    change (mapEqv (mapEqv rhoPerm.symm)) ((mapEqv (mapEqv rhoPerm.symm)) M) ∈ C ↔
      (mapEqv (mapEqv (rhoPerm * rhoPerm).symm)) M ∈ C
    have : (mapEqv (mapEqv rhoPerm.symm)) ((mapEqv (mapEqv rhoPerm.symm)) M) =
        (mapEqv (mapEqv (rhoPerm * rhoPerm).symm)) M := by
      ext e; simp only [mapEqv_mem_iff]
      change (mapEqv rhoPerm) ((mapEqv rhoPerm) e) ∈ M ↔ (mapEqv (rhoPerm * rhoPerm)) e ∈ M
      rw [mapEqv_trans]; rfl
    rw [this]
  rw [h3, rhoPerm_sq_eq_inv]

lemma rhoPerm_moves_e0 : mapEqv rhoPerm (decEdge 0) ≠ decEdge 0 := by decide +kernel
lemma rhoPerm_inv_moves_e0 : mapEqv rhoPerm⁻¹ (decEdge 0) ≠ decEdge 0 := by decide +kernel

lemma cover_compat09 (cov : Cover6) (k1 k2 : Fin 6) :
    (c09Tab384 >>> (384 * fiToLB (bucketF0 cov k1))).testBit (fiToLB (bucketF0 (permCover6 rhoPerm⁻¹ cov) k2)) = true := by
  obtain ⟨i1, hi1⟩ := (bucketF0_eq_rawF0 cov).1 k1
  obtain ⟨i2, hi2⟩ := (bucketF0_eq_rawF0 (permCover6 rhoPerm⁻¹ cov)).1 k2
  rw [hi1, hi2, testBit_c09Tab384 (rawF0_spec cov i1).1 (rawF0_spec _ i2).1]
  intro li1 hli1 li2 hli2 hne hf1 hf2 hj1
  apply Bool.eq_false_iff.mpr; intro hj2
  rw [(rawF0_spec cov i1).2, testBit_starMask, dif_pos hli1, decide_eq_true_eq] at hf1
  rw [(rawF0_spec cov i1).2, testBit_starMask, dif_pos hli2, decide_eq_true_eq] at hf2
  have hr1 : rhoInv li1 < 60 := (rhoLab_props (rhoLab_props hli1).1).1
  have hr2 : rhoInv li2 < 60 := (rhoLab_props (rhoLab_props hli2).1).1
  rw [(rawF0_spec _ i2).2, testBit_starMask, dif_pos hr1, decide_eq_true_eq] at hj1
  rw [(rawF0_spec _ i2).2, testBit_starMask, dif_pos hr2, decide_eq_true_eq] at hj2
  let e9 : E6 := permE6 rhoPerm⁻¹ e0Sub
  change decLabel (rhoInv li1) ∈ mapEqv (mapEqv (mapEqv (mapEqv rhoPerm⁻¹))) (cov.stars e9 i2) at hj1
  change decLabel (rhoInv li2) ∈ mapEqv (mapEqv (mapEqv (mapEqv rhoPerm⁻¹))) (cov.stars e9 i2) at hj2
  rw [mapEqv_mem_iff, decLabel_rhoInv hli1, (mapEqv (mapEqv (mapEqv rhoPerm⁻¹))).symm_apply_apply] at hj1
  rw [mapEqv_mem_iff, decLabel_rhoInv hli2, (mapEqv (mapEqv (mapEqv rhoPerm⁻¹))).symm_apply_apply] at hj2
  have hne_e : e0Sub ≠ e9 := fun heq => by
    have hval : decEdge 0 = (mapEqv rhoPerm⁻¹).symm (decEdge 0) := congrArg Subtype.val heq
    have : mapEqv rhoPerm (decEdge 0) = decEdge 0 := by
      change (mapEqv rhoPerm⁻¹).symm (decEdge 0) = decEdge 0; exact hval.symm
    exact rhoPerm_moves_e0 this
  have hle := cov.inter_le e0Sub e9 hne_e i1 i2
  have hsub : ({decLabel li1, decLabel li2} : Finset _) ⊆ cov.stars e0Sub i1 ∩ cov.stars e9 i2 := by
    intro C hC; simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hf1, hj1⟩
    · exact Finset.mem_inter.mpr ⟨hf2, hj2⟩
  have hcard2 : ({decLabel li1, decLabel li2} : Finset _).card = 2 :=
    Finset.card_pair (fun h => hne (decLabel_inj hli1 hli2 h))
  have := Finset.card_le_card hsub; omega

lemma cover_compat014 (cov : Cover6) (k1 k2 : Fin 6) :
    (c014Tab384 >>> (384 * fiToLB (bucketF0 cov k1))).testBit (fiToLB (bucketF0 (permCover6 rhoPerm cov) k2)) = true := by
  obtain ⟨i1, hi1⟩ := (bucketF0_eq_rawF0 cov).1 k1
  obtain ⟨i2, hi2⟩ := (bucketF0_eq_rawF0 (permCover6 rhoPerm cov)).1 k2
  rw [hi1, hi2, testBit_c014Tab384 (rawF0_spec cov i1).1 (rawF0_spec _ i2).1]
  intro li1 hli1 li2 hli2 hne hf1 hf2 hj1
  apply Bool.eq_false_iff.mpr; intro hj2
  rw [(rawF0_spec cov i1).2, testBit_starMask, dif_pos hli1, decide_eq_true_eq] at hf1
  rw [(rawF0_spec cov i1).2, testBit_starMask, dif_pos hli2, decide_eq_true_eq] at hf2
  have hr1 : rhoLab.getD li1 0 < 60 := (rhoLab_props hli1).1
  have hr2 : rhoLab.getD li2 0 < 60 := (rhoLab_props hli2).1
  rw [(rawF0_spec _ i2).2, testBit_starMask, dif_pos hr1, decide_eq_true_eq] at hj1
  rw [(rawF0_spec _ i2).2, testBit_starMask, dif_pos hr2, decide_eq_true_eq] at hj2
  let e14 : E6 := permE6 rhoPerm e0Sub
  change decLabel (rhoLab.getD li1 0) ∈ mapEqv (mapEqv (mapEqv (mapEqv rhoPerm))) (cov.stars e14 i2) at hj1
  change decLabel (rhoLab.getD li2 0) ∈ mapEqv (mapEqv (mapEqv (mapEqv rhoPerm))) (cov.stars e14 i2) at hj2
  rw [mapEqv_mem_iff, decLabel_rhoLab hli1, (mapEqv (mapEqv (mapEqv rhoPerm))).symm_apply_apply] at hj1
  rw [mapEqv_mem_iff, decLabel_rhoLab hli2, (mapEqv (mapEqv (mapEqv rhoPerm))).symm_apply_apply] at hj2
  have hne_e : e0Sub ≠ e14 := fun heq => by
    have hval : decEdge 0 = (mapEqv rhoPerm).symm (decEdge 0) := congrArg Subtype.val heq
    have : mapEqv rhoPerm⁻¹ (decEdge 0) = decEdge 0 := by
      change (mapEqv rhoPerm).symm (decEdge 0) = decEdge 0; exact hval.symm
    exact rhoPerm_inv_moves_e0 this
  have hle := cov.inter_le e0Sub e14 hne_e i1 i2
  have hsub : ({decLabel li1, decLabel li2} : Finset _) ⊆ cov.stars e0Sub i1 ∩ cov.stars e14 i2 := by
    intro C hC; simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hf1, hj1⟩
    · exact Finset.mem_inter.mpr ⟨hf2, hj2⟩
  have hcard2 : ({decLabel li1, decLabel li2} : Finset _).card = 2 :=
    Finset.card_pair (fun h => hne (decLabel_inj hli1 hli2 h))
  have := Finset.card_le_card hsub; omega

-- ============================================================
-- 7. Module D: Stabilizer, Orbits, Minimizer, Enumeration & Master
-- ============================================================

def invPermList (p : List Nat) : List Nat :=
  (List.range 6).map fun y => (List.range 6).foldl (fun acc x => if p.getD x 0 == y then x else acc) 0

def isStabPerm (p : List Nat) : Bool :=
  let q := invPermList p
  p.length == 6 &&
  (List.range 6).all fun u =>
    p.getD u 0 < 6 && q.getD u 0 < 6 &&
    q.getD (p.getD u 0) 0 == u &&
    p.getD (q.getD u 0) 0 == u &&
    ((allEdges.getD 0 0).testBit u == (allEdges.getD 0 0).testBit (q.getD u 0))

def genPerms : List (List Nat) :=
  [[1, 0, 2, 3, 4, 5], [0, 1, 3, 4, 5, 2], [0, 1, 2, 4, 5, 3], [0, 1, 2, 3, 5, 4]]

def genRowTabs : List Nat := [gSwap01, gC4, gC3, gT45]

def tau1List : List Nat := [0, 1, 2, 4, 3, 5]
def tau2List : List Nat := [0, 1, 2, 5, 4, 3]

def checkStabFacts : Bool :=
  (allEdges.getD 0 0 == 3) &&
  (stabPerms.length == 48) &&
  stabPerms.all isStabPerm &&
  genPerms.all isStabPerm &&
  isStabPerm tau1List &&
  isStabPerm tau2List

theorem stabFacts_true : checkStabFacts = true := by decide +kernel

def checkOrbFactsAux (orbs : List (Nat × Nat × Nat)) (g0 g1 g2 g3 : Nat) : Bool :=
  let step (g x : Nat) : Nat := (g >>> (9 * x)) &&& 511
  (List.range 344).all (fun fi =>
    let s0 := step g0 fi
    let s1 := step g1 fi
    let s2 := step g2 fi
    let s3 := step g3 fi
    s0 < 344 && s1 < 344 && s2 < 344 && s3 < 344 &&
    step g0 s0 == fi &&
    step g1 (step g1 (step g1 s1)) == fi &&
    step g2 (step g2 s2) == fi &&
    step g3 s3 == fi) &&
  (orbs.length < 16) &&
  (List.range orbs.length).all (fun oi =>
    let o := orbs.getD oi (0, 0, 0)
    o.2.2 < (1 <<< 344) && o.2.1 < 344 && o.2.2.testBit o.2.1 &&
    (List.range 344).all fun fi => !o.2.2.testBit fi || o.2.1 <= fi) &&
  (List.range 344).all (fun fi =>
    (List.range orbs.length).countP (fun oi => (orbs.getD oi (0, 0, 0)).2.2.testBit fi) == 1)

def checkOrbFacts : Bool := checkOrbFactsAux getRowOrbs gSwap01 gC4 gC3 gT45

theorem orbFacts_true : checkOrbFacts = true := by decide +kernel

-- Unpack checkOrbFactsAux ONCE so no subsequent lemma ever unfolds checkOrbFacts!
structure OrbFactsSpec (orbs : List (Nat × Nat × Nat)) (g0 g1 g2 g3 : Nat) : Prop where
  gen_lt : ∀ fi < 344,
    ((g0 >>> (9 * fi)) &&& 511) < 344 ∧ ((g1 >>> (9 * fi)) &&& 511) < 344 ∧
    ((g2 >>> (9 * fi)) &&& 511) < 344 ∧ ((g3 >>> (9 * fi)) &&& 511) < 344
  gen_ord : ∀ fi < 344,
    let s0 := (g0 >>> (9 * fi)) &&& 511
    let s1 := (g1 >>> (9 * fi)) &&& 511
    let s2 := (g2 >>> (9 * fi)) &&& 511
    let s3 := (g3 >>> (9 * fi)) &&& 511
    ((g0 >>> (9 * s0)) &&& 511) = fi ∧
    ((g1 >>> (9 * ((g1 >>> (9 * ((g1 >>> (9 * s1)) &&& 511))) &&& 511))) &&& 511) = fi ∧
    ((g2 >>> (9 * ((g2 >>> (9 * s2)) &&& 511))) &&& 511) = fi ∧
    ((g3 >>> (9 * s3)) &&& 511) = fi
  len_lt16 : orbs.length < 16
  orb_props : ∀ oi < orbs.length,
    (orbs.getD oi (0, 0, 0)).2.2 < Nat.pow 2 344 ∧
    (orbs.getD oi (0, 0, 0)).2.1 < 344 ∧
    (orbs.getD oi (0, 0, 0)).2.2.testBit (orbs.getD oi (0, 0, 0)).2.1 = true ∧
    (∀ fi < 344, (orbs.getD oi (0, 0, 0)).2.2.testBit fi = true → (orbs.getD oi (0, 0, 0)).2.1 ≤ fi)
  part_one : ∀ fi < 344,
    (List.range orbs.length).countP (fun oi => (orbs.getD oi (0, 0, 0)).2.2.testBit fi) = 1

lemma orbFactsAux_spec {orbs : List (Nat × Nat × Nat)} {g0 g1 g2 g3 : Nat}
    (h : checkOrbFactsAux orbs g0 g1 g2 g3 = true) : OrbFactsSpec orbs g0 g1 g2 g3 := by
  unfold checkOrbFactsAux at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨fun fi hfi => ?_, fun fi hfi => ?_, h.1.1.2, fun oi hoi => ?_, h.2⟩
  · have hf := h.1.1.1 fi hfi
    exact ⟨hf.1.1.1.1.1.1.1, hf.1.1.1.1.1.1.2, hf.1.1.1.1.1.2, hf.1.1.1.1.2⟩
  · have hf := h.1.1.1 fi hfi
    exact ⟨hf.1.1.1.2, hf.1.1.2, hf.1.2, hf.2⟩
  · have ho := h.1.2 oi hoi
    refine ⟨by simpa [Nat.shiftLeft_eq] using ho.1.1.1, ho.1.1.2, ho.1.2, fun fi hfi hbit => ?_⟩
    have := ho.2 fi hfi
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, hbit] at this
    rcases this with hc | hle; cases hc; exact hle

lemma orbFacts_spec : OrbFactsSpec getRowOrbs gSwap01 gC4 gC3 gT45 :=
  orbFactsAux_spec orbFacts_true

-- Construct an Equiv.Perm (Fin 6) fixing decEdge 0 from any p with isStabPerm p = true
def permOfList (p : List Nat) (h : isStabPerm p = true) : Equiv.Perm (Fin 6) :=
  have hall : ∀ u < 6, p.getD u 0 < 6 ∧ (invPermList p).getD u 0 < 6 ∧
      (invPermList p).getD (p.getD u 0) 0 = u ∧ p.getD ((invPermList p).getD u 0) 0 = u := by
    intro u hu; unfold isStabPerm at h
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at h
    have hu' := h.2 u hu
    exact ⟨hu'.1.1.1.1, hu'.1.1.1.2, hu'.1.1.2, hu'.1.2⟩
  { toFun := fun u => ⟨p.getD u.val 0, (hall u.val u.isLt).1⟩
    invFun := fun u => ⟨(invPermList p).getD u.val 0, (hall u.val u.isLt).2.1⟩
    left_inv := fun u => Fin.ext (hall u.val u.isLt).2.2.1
    right_inv := fun u => Fin.ext (hall u.val u.isLt).2.2.2 }

lemma permOfList_matches (p : List Nat) (h : isStabPerm p = true) :
    MatchesPerm p (permOfList p h) := fun _ => rfl

lemma permOfList_fix_e0 (p : List Nat) (h : isStabPerm p = true) :
    mapEqv (permOfList p h) (decEdge 0) = decEdge 0 := by
  have hbit : ∀ u < 6, (allEdges.getD 0 0).testBit u = (allEdges.getD 0 0).testBit ((invPermList p).getD u 0) := by
    intro u hu; unfold isStabPerm at h
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at h
    exact (h.2 u hu).2
  ext u
  rw [mapEqv_mem_iff]
  simp only [decEdge, decEdgeNat, Finset.mem_filter, Finset.mem_univ, true_and]
  change (allEdges.getD 0 0).testBit ((invPermList p).getD u.val 0) = true ↔ (allEdges.getD 0 0).testBit u.val = true
  rw [hbit u.val u.isLt]

lemma allEdges_zero_eq3 : allEdges.getD 0 0 = 3 := by
  have h := stabFacts_true; unfold checkStabFacts at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1

lemma stabPerms_len : stabPerms.length = 48 := by
  have h := stabFacts_true; unfold checkStabFacts at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.2

lemma stabPerms_isStab {pi : Nat} (hpi : pi < 48) : isStabPerm (stabPerms.getD pi []) = true := by
  have h := stabFacts_true; unfold checkStabFacts at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have hmem : stabPerms.getD pi [] ∈ stabPerms := by
    rw [List.getD_eq_getElem _ _ (by rw [stabPerms_len]; exact hpi)]; exact List.getElem_mem _
  exact h.1.1.1.2 _ hmem

def stabPerm (pi : Fin 48) : Equiv.Perm (Fin 6) :=
  permOfList (stabPerms.getD pi.val []) (stabPerms_isStab pi.isLt)

lemma stabPerm_matches (pi : Fin 48) : MatchesPerm (stabPerms.getD pi.val []) (stabPerm pi) :=
  permOfList_matches _ _

lemma stabPerm_fix (pi : Fin 48) : mapEqv (stabPerm pi) (decEdge 0) = decEdge 0 :=
  permOfList_fix_e0 _ _

lemma tau1_isStab : isStabPerm tau1List = true := by
  have h := stabFacts_true; unfold checkStabFacts at h
  simp only [Bool.and_eq_true] at h; exact h.1.2

lemma tau2_isStab : isStabPerm tau2List = true := by
  have h := stabFacts_true; unfold checkStabFacts at h
  simp only [Bool.and_eq_true] at h; exact h.2

def tau1Perm : Equiv.Perm (Fin 6) := permOfList tau1List tau1_isStab
def tau2Perm : Equiv.Perm (Fin 6) := permOfList tau2List tau2_isStab

-- Every σ fixing decEdge 0 matches stabPerm pi for some pi : Fin 48!
lemma decEdge_zero_mem (u : Fin 6) : u ∈ decEdge 0 ↔ u.val = 0 ∨ u.val = 1 := by
  unfold decEdge decEdgeNat
  rw [allEdges_zero_eq3]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases u <;> decide

lemma exists_stabPerm_of_fix {σ : Equiv.Perm (Fin 6)} (hfix : mapEqv σ (decEdge 0) = decEdge 0) :
    ∃ pi : Fin 48, stabPerm pi = σ := by
  have h01 : ∀ u : Fin 6, (σ u).val = 0 ∨ (σ u).val = 1 ↔ u.val = 0 ∨ u.val = 1 := fun u => by
    rw [← decEdge_zero_mem (σ u), ← decEdge_zero_mem u]
    conv_lhs => rw [← hfix]
    exact mapEqv_mem σ (decEdge 0) u
  have hp_mem : [(σ 0).val, (σ 1).val, (σ 2).val, (σ 3).val, (σ 4).val, (σ 5).val] ∈ stabPerms := by
    have h4 : [(σ 2).val, (σ 3).val, (σ 4).val, (σ 5).val] ∈ perms4 := by
      have hin : ∀ u : Fin 6, 2 ≤ u.val → (σ u).val ∈ ([2, 3, 4, 5] : List Nat) := fun u hu => by
        have hnot : ¬ ((σ u).val = 0 ∨ (σ u).val = 1) := by rw [h01 u]; omega
        have hlt := (σ u).isLt
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have hne : ∀ u v : Fin 6, u ≠ v → (σ u).val ≠ (σ v).val := fun u v huv h => huv (σ.injective (Fin.ext h))
      unfold perms4
      simp only [List.mem_flatMap, List.mem_filter, List.mem_map, bne_iff_ne, Bool.and_eq_true]
      exact ⟨(σ 2).val, hin 2 (by decide), (σ 3).val, ⟨hin 3 (by decide), hne 3 2 (by decide)⟩,
        (σ 4).val, ⟨hin 4 (by decide), hne 4 2 (by decide), hne 4 3 (by decide)⟩,
        (σ 5).val, ⟨hin 5 (by decide), ⟨hne 5 2 (by decide), hne 5 3 (by decide)⟩, hne 5 4 (by decide)⟩, rfl⟩
    have h0 : (σ 0).val = 0 ∨ (σ 0).val = 1 := (h01 0).mpr (Or.inl rfl)
    have h1 : (σ 1).val = 0 ∨ (σ 1).val = 1 := (h01 1).mpr (Or.inr rfl)
    have hne01 : (σ 0).val ≠ (σ 1).val := fun h => by have := σ.injective (Fin.ext h); cases this
    unfold stabPerms
    rw [List.mem_append, List.mem_map, List.mem_map]
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · omega
    · left; exact ⟨_, h4, by simp [h0, h1]⟩
    · right; exact ⟨_, h4, by simp [h0, h1]⟩
    · omega
  obtain ⟨pi, hpi_lt, hpi_eq⟩ := List.mem_iff_getElem.mp hp_mem
  have hpi48 : pi < 48 := by rw [← stabPerms_len]; exact hpi_lt
  refine ⟨⟨pi, hpi48⟩, ?_⟩
  have hgd : stabPerms.getD pi [] = [(σ 0).val, (σ 1).val, (σ 2).val, (σ 3).val, (σ 4).val, (σ 5).val] := by
    rw [List.getD_eq_getElem _ _ hpi_lt]; exact hpi_eq
  ext u
  change (stabPerms.getD pi []).getD u.val 0 = (σ u).val
  rw [hgd]; fin_cases u <;> rfl

-- Pointwise action of actRow and packRowPerm
def actRow (p : List Nat) (fi : Nat) : Nat :=
  ofs0IdxPack bl0Tab (applyLabPack (packDC 6 7 (permLabTable p)) ((ofs0Tab >>> (60 * fi)) &&& mask60))

lemma piv9_lt512 (w : Nat) : piv9 w < 512 := by
  unfold piv9
  dsimp only
  have hstep : ∀ (a k : Nat) (b : Bool), (if b then a else a + k) ≤ a + k := fun a k b => by
    cases b <;> simp
  have h0 : (if (w >>> 256 == 0) = true then 0 else 256) ≤ 256 := by cases (w >>> 256 == 0) <;> simp
  set a0 := if (w >>> 256 == 0) = true then 0 else 256
  set w0 := if (w >>> 256 == 0) = true then w else w >>> 256
  have h1 : (if (w0 >>> 128 == 0) = true then a0 else a0 + 128) ≤ 256 + 128 := le_trans (hstep a0 128 _) (by omega)
  set a1 := if (w0 >>> 128 == 0) = true then a0 else a0 + 128
  set w1 := if (w0 >>> 128 == 0) = true then w0 else w0 >>> 128
  have h2 : (if (w1 >>> 64 == 0) = true then a1 else a1 + 64) ≤ 384 + 64 := le_trans (hstep a1 64 _) (by omega)
  set a2 := if (w1 >>> 64 == 0) = true then a1 else a1 + 64
  set w2 := if (w1 >>> 64 == 0) = true then w1 else w1 >>> 64
  have h3 : (if (w2 >>> 32 == 0) = true then a2 else a2 + 32) ≤ 448 + 32 := le_trans (hstep a2 32 _) (by omega)
  set a3 := if (w2 >>> 32 == 0) = true then a2 else a2 + 32
  set w3 := if (w2 >>> 32 == 0) = true then w2 else w2 >>> 32
  have h4 : (if (w3 >>> 16 == 0) = true then a3 else a3 + 16) ≤ 480 + 16 := le_trans (hstep a3 16 _) (by omega)
  set a4 := if (w3 >>> 16 == 0) = true then a3 else a3 + 16
  set w4 := if (w3 >>> 16 == 0) = true then w3 else w3 >>> 16
  have h5 : (if (w4 >>> 8 == 0) = true then a4 else a4 + 8) ≤ 496 + 8 := le_trans (hstep a4 8 _) (by omega)
  set a5 := if (w4 >>> 8 == 0) = true then a4 else a4 + 8
  set w5 := if (w4 >>> 8 == 0) = true then w4 else w4 >>> 8
  have h6 : (if (w5 >>> 4 == 0) = true then a5 else a5 + 4) ≤ 504 + 4 := le_trans (hstep a5 4 _) (by omega)
  set a6 := if (w5 >>> 4 == 0) = true then a5 else a5 + 4
  set w6 := if (w5 >>> 4 == 0) = true then w5 else w5 >>> 4
  have h7 : (if (w6 >>> 2 == 0) = true then a6 else a6 + 2) ≤ 508 + 2 := le_trans (hstep a6 2 _) (by omega)
  set a7 := if (w6 >>> 2 == 0) = true then a6 else a6 + 2
  set w7 := if (w6 >>> 2 == 0) = true then w6 else w6 >>> 2
  have h8 : (if (w7 >>> 1 == 0) = true then a7 else a7 + 1) ≤ 510 + 1 := le_trans (hstep a7 1 _) (by omega)
  exact lt_of_le_of_lt h8 (by omega)

lemma packRowPerm_getD {p : List Nat} {fi : Nat} (hfi : fi < 344) :
    ((packRowPerm (permRowList p) >>> (9 * fi)) &&& 511) = actRow p fi := by
  have h511 : (511 : Nat) = (1 <<< 9) - 1 := rfl
  rw [packRowPerm, h511, packDC_getD_mask (by omega) (by unfold permRowList; simp [ofs0_len])
    (fun x hx => by
      unfold permRowList at hx; rcases List.mem_map.mp hx with ⟨f, _, rfl⟩
      exact lt_of_lt_of_le (piv9_lt512 _) (by norm_num))
    (by unfold permRowList; simp [ofs0_len]; exact hfi)]
  unfold permRowList actRow
  rw [getD_map_of_lt _ ofs0 0 0 (by rw [ofs0_len]; exact hfi), ofs0Tab_getD hfi]

lemma rawF0_permCover6 {p : List Nat} {σ : Equiv.Perm (Fin 6)} (hp : MatchesPerm p σ)
    (hfix : mapEqv σ (decEdge 0) = decEdge 0) (cov : Cover6) (i : Fin 6) :
    rawF0 (permCover6 σ cov) i = actRow p (rawF0 cov i) := by
  unfold actRow
  rw [ofs0Tab_getD (rawF0_spec cov i).1, (rawF0_spec cov i).2,
      ← permCover6_stab_starMask hp hfix cov i, ← (rawF0_spec (permCover6 σ cov) i).2,
      ofs0IdxPack_spec (rawF0_spec (permCover6 σ cov) i).1]

lemma mapEqv_one {α : Type} [DecidableEq α] (s : Finset α) : mapEqv (1 : Equiv.Perm α) s = s := by
  ext x; rw [mapEqv_mem_iff]; rfl

lemma permCover6_one (cov : Cover6) : permCover6 1 cov = cov := by
  cases cov with | mk stars _ _ _ =>
  simp only [permCover6, Cover6.mk.injEq]
  funext e i; ext C
  rw [mapEqv_mem_iff]
  have hpe : permE6 1 e = e := Subtype.ext (by ext x; unfold permE6; dsimp only; rw [mapEqv_symm_mem_iff]; rfl)
  have hC : (mapEqv (mapEqv (mapEqv (1 : Equiv.Perm (Fin 6))))).symm C = C := by
    ext M; rw [mapEqv_symm_mem_iff]
    have hM : mapEqv (mapEqv (1 : Equiv.Perm (Fin 6))) M = M := by
      ext f; rw [mapEqv_mem_iff]
      have hf : (mapEqv (1 : Equiv.Perm (Fin 6))).symm f = f := by ext x; rw [mapEqv_symm_mem_iff]; rfl
      rw [hf]
    rw [hM]
  change (mapEqv (mapEqv (mapEqv (1 : Equiv.Perm (Fin 6))))).symm C ∈ stars (permE6 1 e) i ↔ C ∈ stars e i
  rw [hpe, hC]

-- Generator perms & orbit reachability
lemma genPerms_isStab {gi : Nat} (hgi : gi < 4) : isStabPerm (genPerms.getD gi []) = true := by
  have h := stabFacts_true; unfold checkStabFacts at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have hmem : genPerms.getD gi [] ∈ genPerms := by
    rw [List.getD_eq_getElem _ _ (by exact hgi)]; exact List.getElem_mem _
  exact h.1.1.2 _ hmem

def genPerm (gi : Nat) : Equiv.Perm (Fin 6) :=
  if h : gi < 4 then permOfList (genPerms.getD gi []) (genPerms_isStab h) else 1

lemma genPerm_fix (gi : Nat) : mapEqv (genPerm gi) (decEdge 0) = decEdge 0 := by
  unfold genPerm; split_ifs with h
  · exact permOfList_fix_e0 _ _
  · exact mapEqv_one _

lemma genRowTabs_0 : genRowTabs.getD 0 0 = gSwap01 := by unfold genRowTabs; simp
lemma genRowTabs_1 : genRowTabs.getD 1 0 = gC4 := by unfold genRowTabs; simp
lemma genRowTabs_2 : genRowTabs.getD 2 0 = gC3 := by unfold genRowTabs; simp
lemma genRowTabs_3 : genRowTabs.getD 3 0 = gT45 := by unfold genRowTabs; simp

lemma genRowTab_getD {gi fi : Nat} (hgi : gi < 4) (hfi : fi < 344) :
    ((genRowTabs.getD gi 0 >>> (9 * fi)) &&& 511) = actRow (genPerms.getD gi []) fi := by
  have : gi = 0 ∨ gi = 1 ∨ gi = 2 ∨ gi = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · rw [genRowTabs_0, gSwap01, show genPerms.getD 0 [] = [1, 0, 2, 3, 4, 5] by decide]; exact packRowPerm_getD hfi
  · rw [genRowTabs_1, gC4, show genPerms.getD 1 [] = [0, 1, 3, 4, 5, 2] by decide]; exact packRowPerm_getD hfi
  · rw [genRowTabs_2, gC3, show genPerms.getD 2 [] = [0, 1, 2, 4, 5, 3] by decide]; exact packRowPerm_getD hfi
  · rw [genRowTabs_3, gT45, show genPerms.getD 3 [] = [0, 1, 2, 3, 5, 4] by decide]; exact packRowPerm_getD hfi

lemma genRowTab_lt {gi fi : Nat} (hgi : gi < 4) (hfi : fi < 344) :
    ((genRowTabs.getD gi 0 >>> (9 * fi)) &&& 511) < 344 := by
  have hf := orbFacts_spec.gen_lt fi hfi
  have : gi = 0 ∨ gi = 1 ∨ gi = 2 ∨ gi = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · rw [genRowTabs_0]; exact hf.1
  · rw [genRowTabs_1]; exact hf.2.1
  · rw [genRowTabs_2]; exact hf.2.2.1
  · rw [genRowTabs_3]; exact hf.2.2.2

def applyWordRow (w : List Nat) (x : Nat) : Nat :=
  w.foldl (fun cur gi => (genRowTabs.getD gi 0 >>> (9 * cur)) &&& 511) x

def permOfWord : List Nat → Equiv.Perm (Fin 6)
  | [] => 1
  | gi :: ws => permOfWord ws * genPerm gi

lemma permOfWord_fix (w : List Nat) : mapEqv (permOfWord w) (decEdge 0) = decEdge 0 := by
  induction w with
  | nil => exact mapEqv_one _
  | cons gi ws ih =>
    unfold permOfWord
    have : mapEqv (permOfWord ws * genPerm gi) (decEdge 0) = mapEqv (permOfWord ws) (mapEqv (genPerm gi) (decEdge 0)) := by
      rw [mapEqv_trans]; rfl
    rw [this, genPerm_fix gi, ih]

lemma rawF0_permOfWord (w : List Nat) (hw : ∀ gi ∈ w, gi < 4) (cov : Cover6) (j : Fin 6) :
    rawF0 (permCover6 (permOfWord w) cov) j = applyWordRow w (rawF0 cov j) := by
  induction w generalizing cov with
  | nil => simp [permOfWord, applyWordRow, permCover6_one]
  | cons gi ws ih =>
    have hgi : gi < 4 := hw gi (by simp)
    have hws : ∀ g ∈ ws, g < 4 := fun g hg => hw g (by simp [hg])
    unfold permOfWord applyWordRow
    rw [List.foldl_cons, ← permCover6_mul, ih hws (permCover6 (genPerm gi) cov)]
    have hstep : rawF0 (permCover6 (genPerm gi) cov) j =
        (genRowTabs.getD gi 0 >>> (9 * rawF0 cov j)) &&& 511 := by
      rw [genRowTab_getD hgi (rawF0_spec cov j).1]
      have hm : MatchesPerm (genPerms.getD gi []) (genPerm gi) := by
        unfold genPerm; rw [dif_pos hgi]; exact permOfList_matches _ _
      exact rawF0_permCover6 hm (genPerm_fix gi) cov j
    rw [hstep]; rfl

def ReachRow (x y : Nat) : Prop :=
  ∃ w : List Nat, (∀ gi ∈ w, gi < 4) ∧ applyWordRow w x = y

lemma reachRow_refl (x : Nat) : ReachRow x x := ⟨[], (fun _ h => by cases h), rfl⟩

lemma reachRow_trans {x y z : Nat} (h1 : ReachRow x y) (h2 : ReachRow y z) : ReachRow x z := by
  obtain ⟨w1, hw1, heq1⟩ := h1
  obtain ⟨w2, hw2, heq2⟩ := h2
  refine ⟨w1 ++ w2, fun g hg => (List.mem_append.mp hg).elim (hw1 g) (hw2 g), ?_⟩
  unfold applyWordRow at heq1 heq2 ⊢
  rw [List.foldl_append, heq1]; exact heq2

lemma reachRow_step {x gi : Nat} (hgi : gi < 4) :
    ReachRow x ((genRowTabs.getD gi 0 >>> (9 * x)) &&& 511) :=
  ⟨[gi], (fun g hg => by simp at hg; omega), rfl⟩

lemma reachRow_step_symm {x gi : Nat} (hx : x < 344) (hgi : gi < 4) :
    ReachRow ((genRowTabs.getD gi 0 >>> (9 * x)) &&& 511) x := by
  have hf := orbFacts_spec.gen_ord x hx
  have : gi = 0 ∨ gi = 1 ∨ gi = 2 ∨ gi = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · refine ⟨[0], (fun g hg => by simp at hg; omega), ?_⟩
    simp only [applyWordRow, List.foldl_cons, List.foldl_nil, genRowTabs_0]; exact hf.1
  · refine ⟨[1, 1, 1], (fun g hg => by simp at hg; omega), ?_⟩
    simp only [applyWordRow, List.foldl_cons, List.foldl_nil, genRowTabs_1]; exact hf.2.1
  · refine ⟨[2, 2], (fun g hg => by simp at hg; omega), ?_⟩
    simp only [applyWordRow, List.foldl_cons, List.foldl_nil, genRowTabs_2]; exact hf.2.2.1
  · refine ⟨[3], (fun g hg => by simp at hg; omega), ?_⟩
    simp only [applyWordRow, List.foldl_cons, List.foldl_nil, genRowTabs_3]; exact hf.2.2.2

lemma reachRow_symm {x y : Nat} (hx : x < 344) (h : ReachRow x y) : ReachRow y x := by
  obtain ⟨w, hw, rfl⟩ := h
  induction w generalizing x with
  | nil => exact reachRow_refl x
  | cons gi ws ih =>
    have hgi : gi < 4 := hw gi (by simp)
    have hws : ∀ g ∈ ws, g < 4 := fun g hg => hw g (by simp [hg])
    have hx' : ((genRowTabs.getD gi 0 >>> (9 * x)) &&& 511) < 344 := genRowTab_lt hgi hx
    exact reachRow_trans (ih hx' hws) (reachRow_step_symm hx hgi)

lemma applyGensMask_reach (i0 : Nat) :
    ∀ k todo acc,
      (∀ x, todo.testBit x = true → x < 344 ∧ ReachRow i0 x) →
      (∀ x, acc.testBit x = true → x < 344 ∧ ReachRow i0 x) →
      ∀ x, (applyGensMask genRowTabs k todo acc).testBit x = true → x < 344 ∧ ReachRow i0 x := by
  intro k
  induction k with
  | zero => intro _ _ _ hacc x hx; exact hacc x hx
  | succ k ih =>
    intro todo acc htodo hacc x hx
    unfold applyGensMask at hx
    by_cases ht0 : todo = 0
    · rw [if_pos (beq_iff_eq.mpr ht0)] at hx; exact hacc x hx
    · rw [if_neg (by simp [ht0])] at hx
      have htlt : todo < Nat.pow 2 512 := lt_two_pow_of_testBit fun j hj => by
        apply Bool.eq_false_iff.mpr; intro hb; have := (htodo j hb).1; omega
      have hp9 := piv9_testBit ht0 htlt
      set i := piv9 todo
      have hi := htodo i hp9.2
      have htodo' : ∀ y, (todo ^^^ (1 <<< i)).testBit y = true → y < 344 ∧ ReachRow i0 y := fun y hy => by
        rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at hy
        by_cases hiy : i = y
        · subst hiy; rw [decide_eq_true rfl, hp9.2] at hy; cases hy
        · rw [decide_eq_false hiy, Bool.xor_false] at hy; exact htodo y hy
      have hacc' : ∀ y, (genRowTabs.foldl (fun a g => a ||| (1 <<< ((g >>> (9 * i)) &&& 511))) acc).testBit y = true →
          y < 344 ∧ ReachRow i0 y := by
        intro y hy
        have hfold : ∀ (l : List Nat) (a0 : Nat),
            (l.foldl (fun a g => a ||| (1 <<< ((g >>> (9 * i)) &&& 511))) a0).testBit y = true →
            a0.testBit y = true ∨ ∃ g ∈ l, ((g >>> (9 * i)) &&& 511) = y := by
          intro l
          induction l with
          | nil => intro a0 h0; exact Or.inl h0
          | cons g gs ihg =>
            intro a0 h0; rw [List.foldl_cons] at h0
            rcases ihg _ h0 with ha | ⟨g', hg', heq⟩
            · rw [Nat.testBit_lor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at ha
              rcases ha with ha | heq
              · exact Or.inl ha
              · exact Or.inr ⟨g, by simp, heq⟩
            · exact Or.inr ⟨g', by simp [hg'], heq⟩
        rcases hfold genRowTabs acc hy with ha | ⟨g, hg, heq⟩
        · exact hacc y ha
        · obtain ⟨gi, hgi, hget⟩ := mem_iff_getD.mp hg
          have hgi4 : gi < 4 := hgi
          rw [← hget] at heq; subst heq
          exact ⟨genRowTab_lt hgi4 hi.1, reachRow_trans hi.2 (reachRow_step hgi4)⟩
      exact ih _ _ htodo' hacc' x hx

lemma orbClosure_reach (i0 : Nat) :
    ∀ k front seen,
      (∀ x, front.testBit x = true → x < 344 ∧ ReachRow i0 x) →
      (∀ x, seen.testBit x = true → x < 344 ∧ ReachRow i0 x) →
      ∀ x, (orbClosure genRowTabs k front seen).testBit x = true → x < 344 ∧ ReachRow i0 x := by
  intro k
  induction k with
  | zero => intro _ _ _ hseen x hx; exact hseen x hx
  | succ k ih =>
    intro front seen hfront hseen x hx
    unfold orbClosure at hx
    by_cases hf0 : front = 0
    · rw [if_pos (beq_iff_eq.mpr hf0)] at hx; exact hseen x hx
    · rw [if_neg (by simp [hf0])] at hx
      have hnxt := applyGensMask_reach i0 50 front 0 hfront (fun y hy => by simp at hy)
      have hnew : ∀ y, ((applyGensMask genRowTabs 50 front 0) &&& (mask344 ^^^ seen)).testBit y = true →
          y < 344 ∧ ReachRow i0 y := fun y hy => by
        rw [Nat.testBit_land, Bool.and_eq_true] at hy; exact hnxt y hy.1
      have hseen' : ∀ y, (seen ||| ((applyGensMask genRowTabs 50 front 0) &&& (mask344 ^^^ seen))).testBit y = true →
          y < 344 ∧ ReachRow i0 y := fun y hy => by
        rw [Nat.testBit_lor, Bool.or_eq_true] at hy
        exact hy.elim (hseen y) (hnew y)
      exact ih _ _ hnew hseen' x hx

lemma getRowOrbs_from_closure {cnt rep om : Nat} (hmem : (cnt, rep, om) ∈ getRowOrbs) :
    ∃ i0 < 344, om = orbClosure genRowTabs 10 (1 <<< i0) (1 <<< i0) := by
  unfold getRowOrbs at hmem
  have hmem' := (insSort_perm _ _).mem_iff.mp hmem
  have hfold : ∀ (l : List Nat) (s0 : Nat) (acc0 : List (Nat × Nat × Nat)),
      (∀ x ∈ l, x < 344) →
      (∀ c r m, (c, r, m) ∈ acc0 → ∃ i0 < 344, m = orbClosure genRowTabs 10 (1 <<< i0) (1 <<< i0)) →
      ∀ c r m, (c, r, m) ∈ (l.foldl (fun (seen, acc) i =>
        if seen.testBit i then (seen, acc)
        else
          let orb := orbClosure genRowTabs 10 (1 <<< i) (1 <<< i)
          let cnt := popCountBits 50 orb 0
          let rep := piv9 (orb ^^^ (orb &&& (orb - 1)))
          (seen ||| orb, (cnt, rep, orb) :: acc)) (s0, acc0)).2 →
      ∃ i0 < 344, m = orbClosure genRowTabs 10 (1 <<< i0) (1 <<< i0) := by
    intro l
    induction l with
    | nil => intro _ _ _ hacc c r m hm; exact hacc c r m hm
    | cons i is ih =>
      intro s0 acc0 hl hacc c r m hm
      rw [List.foldl_cons] at hm
      dsimp only at hm
      split_ifs at hm
      · exact ih s0 acc0 (fun x hx => hl x (by simp [hx])) hacc c r m hm
      · refine ih _ _ (fun x hx => hl x (by simp [hx])) ?_ c r m hm
        intro c' r' m' hm'
        rcases List.mem_cons.mp hm' with heq | hm''
        · cases heq; exact ⟨i, hl i (by simp), rfl⟩
        · exact hacc c' r' m' hm''
  exact hfold (List.range 344) 0 [] (fun x hx => List.mem_range.mp hx) (fun _ _ _ h => by cases h) cnt rep om hmem'

-- Orbit partition & rowKeyTab specs
lemma getRowOrbs_len_lt16 : getRowOrbs.length < 16 := orbFacts_spec.len_lt16

lemma getRowOrbs_props {oi : Nat} (hoi : oi < getRowOrbs.length) :
    (getRowOrbs.getD oi (0, 0, 0)).2.2 < Nat.pow 2 344 ∧
    (getRowOrbs.getD oi (0, 0, 0)).2.1 < 344 ∧
    (getRowOrbs.getD oi (0, 0, 0)).2.2.testBit (getRowOrbs.getD oi (0, 0, 0)).2.1 = true ∧
    (∀ fi < 344, (getRowOrbs.getD oi (0, 0, 0)).2.2.testBit fi = true → (getRowOrbs.getD oi (0, 0, 0)).2.1 ≤ fi) :=
  orbFacts_spec.orb_props oi hoi

lemma orbIdxAux_spec (orbs : List (Nat × Nat × Nat))
    (hpart : ∀ fi < 344, (List.range orbs.length).countP (fun oi => (orbs.getD oi (0, 0, 0)).2.2.testBit fi) = 1)
    {fi : Nat} (hfi : fi < 344) :
    orbIdxAux orbs fi < orbs.length ∧
    (orbs.getD (orbIdxAux orbs fi) (0, 0, 0)).2.2.testBit fi = true ∧
    (∀ oi < orbs.length, (orbs.getD oi (0, 0, 0)).2.2.testBit fi = true → oi = orbIdxAux orbs fi) := by
  have hcnt := hpart fi hfi
  have hex : ∃ oi < orbs.length, (orbs.getD oi (0, 0, 0)).2.2.testBit fi = true := by
    have hpos : 0 < (List.range orbs.length).countP (fun oi => (orbs.getD oi (0, 0, 0)).2.2.testBit fi) := by omega
    obtain ⟨oi, hoi, ht⟩ := List.countP_pos_iff.mp hpos
    exact ⟨oi, List.mem_range.mp hoi, ht⟩
  obtain ⟨oi0, hoi0, hbit0⟩ := hex
  have huniq : ∀ oi < orbs.length, (orbs.getD oi (0, 0, 0)).2.2.testBit fi = true → oi = oi0 := by
    intro oi hoi hbit
    by_contra hne
    have hge2 : ∀ (l : List Nat) (a b : Nat) (p : Nat → Bool), l.Nodup → a ∈ l → b ∈ l → a ≠ b →
        p a = true → p b = true → 2 ≤ l.countP p := by
      intro l
      induction l with
      | nil => intro _ _ _ _ ha; cases ha
      | cons u us ih =>
        intro a b p hnd ha hb hab hpa hpb
        rcases List.nodup_cons.mp hnd with ⟨hu, hnd'⟩
        rw [List.countP_cons]
        rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
        · exact absurd rfl hab
        · have hpos : 0 < us.countP p := List.countP_pos_iff.mpr ⟨b, hb', hpb⟩
          rw [hpa]; simp only [↓reduceIte]; omega
        · have hpos : 0 < us.countP p := List.countP_pos_iff.mpr ⟨a, ha', hpa⟩
          rw [hpb]; simp only [↓reduceIte]; omega
        · have := ih a b p hnd' ha' hb' hab hpa hpb; omega
    have := hge2 (List.range orbs.length) oi oi0
      (fun k => (orbs.getD k (0, 0, 0)).2.2.testBit fi)
      List.nodup_range (List.mem_range.mpr hoi) (List.mem_range.mpr hoi0) hne hbit hbit0
    omega
  have hfold_eq : orbIdxAux orbs fi = oi0 := by
    unfold orbIdxAux
    have hgen : ∀ (l : List ((Nat × Nat × Nat) × Nat)) (init : Nat),
        (∀ x ∈ l, x.1.2.2.testBit fi = true → x.2 = oi0) →
        (init = oi0 ∨ ∃ x ∈ l, x.1.2.2.testBit fi = true) →
        l.foldl (fun acc ((_, _, om), idx) => if om.testBit fi then idx else acc) init = oi0 := by
      intro l
      induction l with
      | nil => rintro init _ (rfl | ⟨x, hx, _⟩); rfl; cases hx
      | cons y ys ih =>
        intro init hall hor
        rw [List.foldl_cons]
        rcases y with ⟨⟨yc, yr, yom⟩, yidx⟩
        dsimp only
        cases hy : yom.testBit fi
        · rw [if_neg (by simp)]
          apply ih init (fun x hx => hall x (by simp [hx]))
          rcases hor with rfl | ⟨x, hx, hxt⟩
          · exact Or.inl rfl
          · rcases List.mem_cons.mp hx with rfl | hx'
            · dsimp only at hxt; rw [hy] at hxt; cases hxt
            · exact Or.inr ⟨x, hx', hxt⟩
        · have hyidx : yidx = oi0 := hall ((yc, yr, yom), yidx) (by simp) hy
          rw [if_pos rfl, hyidx]
          exact ih oi0 (fun x hx => hall x (by simp [hx])) (Or.inl rfl)
    apply hgen
    · intro x hx hxt
      rcases List.mem_zipIdx hx with ⟨_, hlt, hget⟩
      simp only [Nat.zero_add, Nat.sub_zero] at hlt hget
      have hgd : orbs.getD x.2 (0, 0, 0) = x.1 := by rw [List.getD_eq_getElem _ _ hlt, ← hget]
      rw [← hgd] at hxt
      exact huniq x.2 hlt hxt
    · right
      have hzi : oi0 < orbs.zipIdx.length := by rw [List.length_zipIdx]; exact hoi0
      refine ⟨(orbs[oi0]'hoi0, oi0), ?_, ?_⟩
      · have h := List.getElem_mem hzi
        rwa [List.getElem_zipIdx, Nat.zero_add] at h
      · dsimp only
        rw [← List.getD_eq_getElem orbs (0, 0, 0) hoi0]
        exact hbit0
  rw [hfold_eq]
  exact ⟨hoi0, hbit0, huniq⟩

lemma orbIdx_spec {fi : Nat} (hfi : fi < 344) :
    orbIdx fi < getRowOrbs.length ∧
    (getRowOrbs.getD (orbIdx fi) (0, 0, 0)).2.2.testBit fi = true ∧
    (∀ oi < getRowOrbs.length, (getRowOrbs.getD oi (0, 0, 0)).2.2.testBit fi = true → oi = orbIdx fi) := by
  unfold orbIdx
  exact orbIdxAux_spec getRowOrbs orbFacts_spec.part_one hfi

def rowKey (fi : Nat) : Nat := (rowKeyTab >>> (13 * fi)) &&& 8191

lemma rowKey_eq {fi : Nat} (hfi : fi < 344) : rowKey fi = orbIdx fi * 512 + fi := by
  have h8191 : (8191 : Nat) = (1 <<< 13) - 1 := rfl
  unfold rowKey rowKeyTab orbIdx
  rw [h8191, packDC_getD_mask (by omega) (by simp)
    (fun x hx => by
      rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
      have hj' : j < 344 := List.mem_range.mp hj
      have hoi : orbIdxAux getRowOrbs j < 16 :=
        lt_trans (orbIdxAux_spec getRowOrbs orbFacts_spec.part_one hj').1 getRowOrbs_len_lt16
      omega)
    (by simp; exact hfi)]
  rw [getD_map_of_lt _ (List.range 344) 0 0 (by simp; exact hfi),
      List.getD_eq_getElem _ _ (by simp; exact hfi), List.getElem_range]

lemma rowKey_lt8192 {fi : Nat} (hfi : fi < 344) : rowKey fi < 8192 := by
  rw [rowKey_eq hfi]
  have := lt_trans (orbIdx_spec hfi).1 getRowOrbs_len_lt16; omega

lemma orbit_trans_to_rep (cov : Cover6) (j : Fin 6) :
    ∃ σ : Equiv.Perm (Fin 6), mapEqv σ (decEdge 0) = decEdge 0 ∧
      rawF0 (permCover6 σ cov) j = (getRowOrbs.getD (orbIdx (rawF0 cov j)) (0, 0, 0)).2.1 := by
  have hfi : rawF0 cov j < 344 := (rawF0_spec cov j).1
  have hoi := orbIdx_spec hfi
  have hmem_orb : getRowOrbs.getD (orbIdx (rawF0 cov j)) (0, 0, 0) ∈ getRowOrbs := by
    rw [List.getD_eq_getElem _ _ hoi.1]; exact List.getElem_mem _
  have hrep_props := getRowOrbs_props hoi.1
  have hbit_fi := hoi.2.1
  have hbit_rep := hrep_props.2.2.1
  generalize htr : getRowOrbs.getD (orbIdx (rawF0 cov j)) (0, 0, 0) = tr at hmem_orb hbit_fi hbit_rep ⊢
  rcases tr with ⟨cnt, rep, om⟩
  dsimp only at hbit_fi hbit_rep ⊢
  obtain ⟨i0, hi0, hcl⟩ := getRowOrbs_from_closure hmem_orb
  have hinit : ∀ x, (1 <<< i0).testBit x = true → x < 344 ∧ ReachRow i0 x := fun x hx => by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hx
    subst hx; exact ⟨hi0, reachRow_refl i0⟩
  have hreach_fi : ReachRow i0 (rawF0 cov j) := by
    rw [hcl] at hbit_fi
    exact (orbClosure_reach i0 10 _ _ hinit hinit _ hbit_fi).2
  have hreach_rep : ReachRow i0 rep := by
    rw [hcl] at hbit_rep
    exact (orbClosure_reach i0 10 _ _ hinit hinit _ hbit_rep).2
  obtain ⟨w, hw, hweq⟩ := reachRow_trans (reachRow_symm hi0 hreach_fi) hreach_rep
  exact ⟨permOfWord w, permOfWord_fix w, (rawF0_permOfWord w hw cov j).trans hweq⟩

-- ============================================================
-- 8. Sorting, keyVal, and Minimizer Theorem
-- ============================================================

lemma insBy_pairwise (x : Nat) : ∀ xs : List Nat, xs.Pairwise (· ≤ ·) → (insBy (· <= ·) x xs).Pairwise (· ≤ ·)
  | [], _ => by simp [insBy]
  | y :: ys, h => by
    unfold insBy
    by_cases hxy : x ≤ y
    · rw [if_pos (decide_eq_true hxy)]
      rw [List.pairwise_cons] at h ⊢
      exact ⟨fun z hz => (List.mem_cons.mp hz).elim (fun h1 => h1 ▸ hxy) (fun h1 => le_trans hxy (h.1 z h1)),
             List.pairwise_cons.mpr h⟩
    · rw [if_neg (by simp [hxy])]
      rw [List.pairwise_cons] at h ⊢
      refine ⟨fun z hz => ?_, insBy_pairwise x ys h.2⟩
      have hz' := (insBy_perm (· <= ·) x ys).mem_iff.mp hz
      rcases List.mem_cons.mp hz' with rfl | hz''
      · omega
      · exact h.1 z hz''

lemma sort6_perm (xs : List Nat) : (sort6 xs).Perm xs := insSort_perm _ xs

lemma sort6_pairwise (xs : List Nat) : (sort6 xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [sort6, insSort]
  | cons x xs ih => exact insBy_pairwise x (sort6 xs) ih

lemma eq_of_perm_pairwise {xs ys : List Nat} (hp : xs.Perm ys)
    (hx : xs.Pairwise (· ≤ ·)) (hy : ys.Pairwise (· ≤ ·)) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact List.Perm.nil_eq hp
  | cons a as ih =>
    cases ys with
    | nil => exact absurd hp.symm (by simp)
    | cons b bs =>
      have hab : a ≤ b := by
        have hb : b ∈ a :: as := hp.symm.mem_iff.mp (by simp)
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact le_rfl
        · exact (List.pairwise_cons.mp hx).1 b hb'
      have hba : b ≤ a := by
        have ha : a ∈ b :: bs := hp.mem_iff.mp (by simp)
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact le_rfl
        · exact (List.pairwise_cons.mp hy).1 a ha'
      have heq : a = b := le_antisymm hab hba
      subst heq
      congr 1
      exact ih (hp.cons_inv) (List.pairwise_cons.mp hx).2 (List.pairwise_cons.mp hy).2

lemma sort6_eq_of_perm {xs ys : List Nat} (h : xs.Perm ys) : sort6 xs = sort6 ys :=
  eq_of_perm_pairwise ((sort6_perm xs).trans (h.trans (sort6_perm ys).symm))
    (sort6_pairwise xs) (sort6_pairwise ys)

def keyVal (xs : List Nat) : Nat := xs.foldl (fun acc x => acc * 8192 + x) 0

lemma keyVal_foldl_shift (xs : List Nat) (init : Nat) :
    xs.foldl (fun acc x => acc * 8192 + x) init = init * 8192 ^ xs.length + keyVal xs := by
  induction xs generalizing init with
  | nil => simp [keyVal]
  | cons a as ih =>
    unfold keyVal
    rw [List.foldl_cons, List.foldl_cons, ih (init * 8192 + a), ih (0 * 8192 + a)]
    simp only [zero_mul, zero_add, List.length_cons, pow_succ']
    ring

lemma keyVal_cons (a : Nat) (as : List Nat) :
    keyVal (a :: as) = a * 8192 ^ as.length + keyVal as := by
  unfold keyVal; rw [List.foldl_cons, zero_mul, zero_add]; exact keyVal_foldl_shift as a

lemma keyVal_lt (xs : List Nat) (h : ∀ x ∈ xs, x < 8192) : keyVal xs < 8192 ^ xs.length := by
  induction xs with
  | nil => simp [keyVal]
  | cons a as ih =>
    rw [keyVal_cons, List.length_cons, pow_succ']
    have ha : a < 8192 := h a (by simp)
    have has : keyVal as < 8192 ^ as.length := ih (fun x hx => h x (by simp [hx]))
    have h1 : a + 1 ≤ 8192 := ha
    have h2 : a * 8192 ^ as.length + 8192 ^ as.length = (a + 1) * 8192 ^ as.length := by ring
    have h3 : (a + 1) * 8192 ^ as.length ≤ 8192 * 8192 ^ as.length := Nat.mul_le_mul_right _ h1
    omega

lemma lexLt_iff_keyVal : ∀ (xs ys : List Nat),
    xs.length = ys.length → (∀ x ∈ xs, x < 8192) → (∀ y ∈ ys, y < 8192) →
    (lexLt xs ys = true ↔ keyVal xs < keyVal ys) := by
  intro xs
  induction xs with
  | nil =>
    intro ys hlen _ _
    cases ys with
    | nil => simp [lexLt, keyVal]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    intro ys hlen hxs hys
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by simpa using hlen
      have hkas : keyVal as < 8192 ^ as.length := keyVal_lt as (fun x hx => hxs x (by simp [hx]))
      have hkbs : keyVal bs < 8192 ^ bs.length := keyVal_lt bs (fun y hy => hys y (by simp [hy]))
      unfold lexLt
      rw [keyVal_cons, keyVal_cons, hlen']
      by_cases hab : a < b
      · rw [if_pos hab]; simp only [true_iff]
        have hle : (a + 1) * 8192 ^ bs.length ≤ b * 8192 ^ bs.length := Nat.mul_le_mul_right _ hab
        have hadd : a * 8192 ^ bs.length + 8192 ^ bs.length = (a + 1) * 8192 ^ bs.length := by ring
        rw [hlen'] at hkas; omega
      · rw [if_neg hab]
        by_cases hba : a > b
        · rw [if_pos hba]; simp only [Bool.false_eq_true, false_iff]
          have hle : (b + 1) * 8192 ^ bs.length ≤ a * 8192 ^ bs.length := Nat.mul_le_mul_right _ hba
          have hadd : b * 8192 ^ bs.length + 8192 ^ bs.length = (b + 1) * 8192 ^ bs.length := by ring
          omega
        · rw [if_neg hba]
          have heq : a = b := by omega
          subst heq
          rw [ih bs hlen' (fun x hx => hxs x (by simp [hx])) (fun y hy => hys y (by simp [hy]))]
          omega

lemma rawF0_perm_bucketF0 (cov : Cover6) :
    ((List.finRange 6).map (bucketF0 cov)).Perm ((List.finRange 6).map (rawF0 cov)) := by
  have hnd_b : ((List.finRange 6).map (bucketF0 cov)).Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_finRange 6)]
    intro k1 _ k2 _ heq
    have b1 := (bucketF0_valid cov).bucket k1
    have b2 := (bucketF0_valid cov).bucket k2
    rw [heq] at b1; exact Fin.ext (b1.symm.trans b2)
  have hnd_r : ((List.finRange 6).map (rawF0 cov)).Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_finRange 6)]
    intro i1 _ i2 _ heq
    obtain ⟨k1, hk1⟩ := (bucketF0_eq_rawF0 cov).2 i1
    obtain ⟨k2, hk2⟩ := (bucketF0_eq_rawF0 cov).2 i2
    have hkeq : k1 = k2 := by
      have b1 := (bucketF0_valid cov).bucket k1
      have b2 := (bucketF0_valid cov).bucket k2
      rw [hk1, heq, ← hk2] at b1; exact Fin.ext (b1.symm.trans b2)
    subst hkeq
    have h1 := (Classical.choose_spec (rawF0_bucket_exists cov k1)).2 i1
      (by change fiToLB (rawF0 cov i1) / 64 = k1.val; rw [← hk1]; exact (bucketF0_valid cov).bucket k1)
    have h2 := (Classical.choose_spec (rawF0_bucket_exists cov k1)).2 i2
      (by change fiToLB (rawF0 cov i2) / 64 = k1.val; rw [← hk2]; exact (bucketF0_valid cov).bucket k1)
    exact h1.trans h2.symm
  rw [List.perm_ext_iff_of_nodup hnd_b hnd_r]
  intro x
  simp only [List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨k, rfl⟩; obtain ⟨i, hi⟩ := (bucketF0_eq_rawF0 cov).1 k; exact ⟨i, hi.symm⟩
  · rintro ⟨i, rfl⟩; obtain ⟨k, hk⟩ := (bucketF0_eq_rawF0 cov).2 i; exact ⟨k, hk⟩

noncomputable def coverKeyList (cov : Cover6) : List Nat :=
  sort6 ((List.finRange 6).map fun j => rowKey (rawF0 cov j))

lemma coverKeyList_props (cov : Cover6) :
    (coverKeyList cov).length = 6 ∧ (∀ x ∈ coverKeyList cov, x < 8192) := by
  refine ⟨by rw [coverKeyList, (sort6_perm _).length_eq]; simp, fun x hx => ?_⟩
  have hx' := (sort6_perm _).mem_iff.mp hx
  rcases List.mem_map.mp hx' with ⟨j, _, rfl⟩
  exact rowKey_lt8192 (rawF0_spec cov j).1

lemma exists_minimizer (cov : Cover6) :
    ∃ pi0 : Fin 48,
      let cov' := permCover6 (stabPerm pi0) cov
      (∀ pi : Fin 48, keyVal (coverKeyList cov') ≤ keyVal (coverKeyList (permCover6 (stabPerm pi) cov'))) ∧
      ∃ k0 : Fin 6,
        bucketF0 cov' k0 = (getRowOrbs.getD (orbIdx (bucketF0 cov' k0)) (0, 0, 0)).2.1 ∧
        (∀ k : Fin 6, orbIdx (bucketF0 cov' k0) ≤ orbIdx (bucketF0 cov' k)) := by
  let f : Fin 48 → Nat := fun pi => keyVal (coverKeyList (permCover6 (stabPerm pi) cov))
  obtain ⟨pi0, _, hmin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  set cov' := permCover6 (stabPerm pi0) cov
  have hmin' : ∀ pi : Fin 48, keyVal (coverKeyList cov') ≤ keyVal (coverKeyList (permCover6 (stabPerm pi) cov')) := by
    intro pi
    rw [permCover6_mul]
    have hfix : mapEqv (stabPerm pi * stabPerm pi0) (decEdge 0) = decEdge 0 := by
      have : mapEqv (stabPerm pi * stabPerm pi0) (decEdge 0) =
          mapEqv (stabPerm pi) (mapEqv (stabPerm pi0) (decEdge 0)) := by rw [mapEqv_trans]; rfl
      rw [this, stabPerm_fix pi0, stabPerm_fix pi]
    obtain ⟨pi', hpi'⟩ := exists_stabPerm_of_fix hfix
    rw [← hpi']
    exact hmin pi' (Finset.mem_univ _)
  refine ⟨pi0, hmin', ?_⟩
  have hkl_len := (coverKeyList_props cov').1
  cases hk : coverKeyList cov' with
  | nil => rw [hk] at hkl_len; simp at hkl_len
  | cons h0 hs =>
    have hh0_mem : h0 ∈ (List.finRange 6).map fun j => rowKey (rawF0 cov' j) :=
      (sort6_perm _).mem_iff.mp (by rw [← coverKeyList, hk]; simp)
    rcases List.mem_map.mp hh0_mem with ⟨j0, _, hj0⟩
    have hh0_le : ∀ j : Fin 6, h0 ≤ rowKey (rawF0 cov' j) := by
      intro j
      have hm : rowKey (rawF0 cov' j) ∈ h0 :: hs := by
        rw [← hk]; exact (sort6_perm _).mem_iff.mpr (List.mem_map.mpr ⟨j, by simp, rfl⟩)
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact le_rfl
      · have hp : (coverKeyList cov').Pairwise (· ≤ ·) := sort6_pairwise _
        rw [hk, List.pairwise_cons] at hp
        exact hp.1 _ hm'
    obtain ⟨k0, hk0⟩ := (bucketF0_eq_rawF0 cov').2 j0
    refine ⟨k0, ?_, ?_⟩
    · rw [hk0]
      have hfi0 := (rawF0_spec cov' j0).1
      have hoi0 := orbIdx_spec hfi0
      have hrep_props := getRowOrbs_props hoi0.1
      have hle_rep := hrep_props.2.2.2 _ hfi0 hoi0.2.1
      have hrep_lt := hrep_props.2.1
      have hoi_rep := ((orbIdx_spec hrep_lt).2.2 _ hoi0.1 hrep_props.2.2.1).symm
      obtain ⟨σ, hσ_fix, hσ_eq⟩ := orbit_trans_to_rep cov' j0
      generalize (getRowOrbs.getD (orbIdx (rawF0 cov' j0)) (0, 0, 0)).2.1 = rep0 at hle_rep hrep_lt hoi_rep hσ_eq ⊢
      apply le_antisymm _ hle_rep
      by_contra hgt
      have hlt_rep : rep0 < rawF0 cov' j0 := Nat.lt_of_not_ge hgt
      obtain ⟨pi, hpi⟩ := exists_stabPerm_of_fix hσ_fix
      rw [← hpi] at hσ_eq
      have hmin_pi := hmin' pi
      have hp_len := (coverKeyList_props (permCover6 (stabPerm pi) cov')).1
      cases hkp : coverKeyList (permCover6 (stabPerm pi) cov') with
      | nil => rw [hkp] at hp_len; simp at hp_len
      | cons p0 ps =>
        have hr_mem : rowKey rep0 ∈ p0 :: ps := by
          rw [← hkp]
          refine (sort6_perm _).mem_iff.mpr (List.mem_map.mpr ⟨j0, by simp, ?_⟩)
          rw [hσ_eq]
        have hp0_le : p0 ≤ rowKey rep0 := by
          rcases List.mem_cons.mp hr_mem with heq | hm'
          · rw [heq]
          · have hp : (coverKeyList (permCover6 (stabPerm pi) cov')).Pairwise (· ≤ ·) := sort6_pairwise _
            rw [hkp, List.pairwise_cons] at hp
            exact hp.1 _ hm'
        have hp0_lt : p0 < h0 := by
          rw [← hj0, rowKey_eq hfi0]
          rw [rowKey_eq hrep_lt, hoi_rep] at hp0_le
          omega
        have hlex : lexLt (coverKeyList (permCover6 (stabPerm pi) cov')) (coverKeyList cov') = true := by
          rw [hkp, hk]; unfold lexLt; rw [if_pos hp0_lt]
        have hkv_lt : keyVal (coverKeyList (permCover6 (stabPerm pi) cov')) < keyVal (coverKeyList cov') :=
          (lexLt_iff_keyVal _ _ (hp_len.trans hkl_len.symm)
            (coverKeyList_props _).2 (coverKeyList_props _).2).mp hlex
        omega
    · intro k
      obtain ⟨j, hj⟩ := (bucketF0_eq_rawF0 cov').1 k
      rw [hk0, hj]
      have hle := hh0_le j
      rw [← hj0, rowKey_eq (rawF0_spec cov' j0).1, rowKey_eq (rawF0_spec cov' j).1] at hle
      have h1 := (rawF0_spec cov' j0).1
      have h2 := (rawF0_spec cov' j).1
      omega

lemma isKilledBy_false_of_minimizer {cov : Cover6}
    (hmin : ∀ pi : Fin 48, keyVal (coverKeyList cov) ≤ keyVal (coverKeyList (permCover6 (stabPerm pi) cov)))
    {L : List Nat} (hL : L.Perm ((List.finRange 6).map (bucketF0 cov))) {pi : Nat} (hpi : pi < 48) :
    isKilledBy rowKeyTab ofs0Tab bl0Tab stabLabTabs L pi = false := by
  have hLr : L.Perm ((List.finRange 6).map (rawF0 cov)) := hL.trans (rawF0_perm_bucketF0 cov)
  have hlt_eq : stabLabTabs.getD pi 0 = packDC 6 7 (permLabTable (stabPerms.getD pi [])) := by
    unfold stabLabTabs
    rw [getD_map_of_lt _ stabPerms [] 0 (by rw [stabPerms_len]; exact hpi)]
  have hkF_eq : sort6 (L.map fun fi => (rowKeyTab >>> (13 * fi)) &&& 8191) = coverKeyList cov :=
    sort6_eq_of_perm (hLr.map rowKey)
  have hkP_eq : sort6 (L.map fun fi =>
      (rowKeyTab >>> (13 * ofs0IdxPack bl0Tab (applyLabPack (stabLabTabs.getD pi 0) ((ofs0Tab >>> (60 * fi)) &&& mask60)))) &&& 8191) =
      coverKeyList (permCover6 (stabPerm ⟨pi, hpi⟩) cov) := by
    apply sort6_eq_of_perm
    have h1 := hLr.map (fun fi => rowKey (actRow (stabPerms.getD pi []) fi))
    have h2 : (L.map fun fi =>
        (rowKeyTab >>> (13 * ofs0IdxPack bl0Tab (applyLabPack (stabLabTabs.getD pi 0) ((ofs0Tab >>> (60 * fi)) &&& mask60)))) &&& 8191) =
        L.map (fun fi => rowKey (actRow (stabPerms.getD pi []) fi)) :=
      List.map_congr_left fun fi _ => by unfold rowKey actRow; rw [hlt_eq]
    rw [h2]
    refine h1.trans ?_
    rw [List.map_map]
    have hfun : (fun fi => rowKey (actRow (stabPerms.getD pi []) fi)) ∘ rawF0 cov =
        fun j => rowKey (rawF0 (permCover6 (stabPerm ⟨pi, hpi⟩) cov) j) := by
      funext j; dsimp only [Function.comp]
      rw [rawF0_permCover6 (stabPerm_matches ⟨pi, hpi⟩) (stabPerm_fix ⟨pi, hpi⟩) cov j]
    rw [hfun]
  unfold isKilledBy; dsimp only
  rw [hkF_eq, hkP_eq]
  apply Bool.eq_false_iff.mpr; intro hlex
  have hlt := (lexLt_iff_keyVal _ _
    ((coverKeyList_props _).1.trans (coverKeyList_props _).1.symm)
    (coverKeyList_props _).2 (coverKeyList_props _).2).mp hlex
  have := hmin ⟨pi, hpi⟩; omega

-- ============================================================
-- 9. Completeness of enumLoop, enumRep, and rawLeaves
-- ============================================================

lemma enumLoop_mono (f : Nat → List (List Nat) → List (List Nat))
    (hf : ∀ fi ac x, x ∈ ac → x ∈ f fi ac) (off : Nat) :
    ∀ lf m ac x, x ∈ ac → x ∈ enumLoop f off lf m ac := by
  intro lf
  induction lf with
  | zero => intro _ _ _ hx; exact hx
  | succ lf ih =>
    intro m ac x hx
    unfold enumLoop
    split_ifs
    · exact hx
    · exact ih _ _ x (hf _ _ x hx)

lemma enumRep_mono (dTab : Nat) :
    ∀ fuel b a cur acc x, x ∈ acc → x ∈ enumRep dTab fuel b a cur acc := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ hx; exact hx
  | succ fuel ih =>
    intro b a cur acc x hx
    unfold enumRep
    split_ifs
    · exact List.mem_cons_of_mem _ hx
    · exact enumLoop_mono _ (fun _ ac y hy => ih _ _ _ ac y hy) _ _ _ acc x hx

lemma bOff_add_mod {fi : Nat} (hfi : fi < 344) :
    bOff (fiToLB fi / 64) + fiToLB fi % 64 = fi := by
  unfold fiToLB
  split_ifs with h1 h2 h3 h4 h5
  · have hq : fi / 64 = 0 := by omega
    have hr : fi % 64 = fi := by omega
    rw [hq, hr]; simp [bOff]
  · have hq : (fi + 4) / 64 = 1 := by omega
    have hr : (fi + 4) % 64 = fi - 60 := by omega
    rw [hq, hr]; simp [bOff]; omega
  · have hq : (fi + 8) / 64 = 2 := by omega
    have hr : (fi + 8) % 64 = fi - 120 := by omega
    rw [hq, hr]; simp [bOff]; omega
  · have hq : (fi + 16) / 64 = 3 := by omega
    have hr : (fi + 16) % 64 = fi - 176 := by omega
    rw [hq, hr]; simp [bOff]; omega
  · have hq : (fi + 24) / 64 = 4 := by omega
    have hr : (fi + 24) % 64 = fi - 232 := by omega
    rw [hq, hr]; simp [bOff]; omega
  · have hq : (fi + 32) / 64 = 5 := by omega
    have hr : (fi + 32) % 64 = fi - 288 := by omega
    rw [hq, hr]; simp [bOff]; omega

lemma fiToLB_mod_lt {fi : Nat} (hfi : fi < 344) :
    fiToLB fi % 64 < if fiToLB fi / 64 < 2 then 60 else 56 := by
  unfold fiToLB
  split_ifs <;> omega

lemma bMask_testBit {k j : Nat} (hj : j < if k < 2 then 60 else 56) :
    (bMask k).testBit j = true := by
  unfold bMask mask60 mask56
  split_ifs with h2
  · simp only [h2, ↓reduceIte] at hj
    rw [show (1 <<< 60) - 1 = 2^60 - 1 by simp [Nat.shiftLeft_eq], Nat.testBit_two_pow_sub_one, decide_eq_true hj]
  · simp only [h2, ↓reduceIte] at hj
    rw [show (1 <<< 56) - 1 = 2^56 - 1 by simp [Nat.shiftLeft_eq], Nat.testBit_two_pow_sub_one, decide_eq_true hj]

lemma bMask_lt60 (k : Nat) : bMask k < 2^60 := by
  simp only [bMask, mask60, mask56, Nat.shiftLeft_eq]; split_ifs <;> norm_num

lemma lowBit_spec {b : Nat} (hb : b ≠ 0) (hlt : b < 64) :
    let k := piv6 (b ^^^ (b &&& (b - 1)))
    k < 6 ∧ b.testBit k = true := by
  have hne : b ^^^ (b &&& (b - 1)) ≠ 0 := by
    intro h0
    have heq : b &&& (b - 1) = b := by
      apply Nat.eq_of_testBit_eq; intro j
      have hj := congrArg (fun x => x.testBit j) h0
      rw [Nat.testBit_xor, Nat.zero_testBit] at hj
      cases h1 : b.testBit j <;> cases h2 : (b &&& (b - 1)).testBit j <;> simp [h1, h2] at hj ⊢
    have hle : b &&& (b - 1) ≤ b - 1 := Nat.and_le_right
    omega
  have hxor_lt : b ^^^ (b &&& (b - 1)) < 2^6 := lt_two_pow_of_testBit fun j hj => by
    rw [Nat.testBit_xor, Nat.testBit_land,
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (show b < 2^6 by omega) (Nat.pow_le_pow_right (by omega) hj))]; rfl
  have hp6 := piv6_spec hne (lt_trans hxor_lt (by norm_num))
  have hk6 : piv6 (b ^^^ (b &&& (b - 1))) < 6 := by
    by_contra hge
    have := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hxor_lt (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
    rw [hp6.2.1] at this; cases this
  have hbit : b.testBit (piv6 (b ^^^ (b &&& (b - 1)))) = true := by
    have ht := hp6.2.1
    rw [Nat.testBit_xor, Nat.testBit_land] at ht
    cases hb' : b.testBit (piv6 (b ^^^ (b &&& (b - 1))))
    · rw [hb'] at ht; simp at ht
    · rfl
  exact ⟨hk6, hbit⟩

lemma enumRep_complete {F : Fin 6 → Nat} (hF : ValidOF F) :
    ∀ fuel b a cur acc,
      b < 64 →
      (List.range 60).countP (fun j => b.testBit j) ≤ fuel →
      (∀ k : Fin 6, b.testBit k.val = true → a.testBit (fiToLB (F k)) = true) →
      (∀ k : Fin 6, b.testBit k.val = false → F k ∈ cur) →
      cur.Nodup →
      (∀ x ∈ cur, ∃ k : Fin 6, b.testBit k.val = false ∧ x = F k) →
      ∃ L ∈ enumRep disjTab384 (fuel + 1) b a cur acc, L.Perm ((List.finRange 6).map F) := by
  intro fuel
  induction fuel with
  | zero =>
    intro b a cur acc hblt hcnt _ hcur_in hnd hcur_sub
    have hb0 : b = 0 := by
      apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
      by_cases hj : j < 60
      · apply Bool.eq_false_iff.mpr; intro ht
        have hpos : 0 < (List.range 60).countP (fun j => b.testBit j) :=
          List.countP_pos_iff.mpr ⟨j, List.mem_range.mpr hj, ht⟩
        omega
      · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (lt_trans hblt (by norm_num)) (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hj)))
    subst hb0
    refine ⟨cur, by simp [enumRep], ?_⟩
    have hnd_F : ((List.finRange 6).map F).Nodup := by
      rw [List.nodup_map_iff_inj_on (List.nodup_finRange 6)]
      intro k1 _ k2 _ heq
      have b1 := hF.bucket k1; have b2 := hF.bucket k2
      rw [heq] at b1; exact Fin.ext (b1.symm.trans b2)
    rw [List.perm_ext_iff_of_nodup hnd hnd_F]
    intro x; simp only [List.mem_map, List.mem_finRange, true_and]
    constructor
    · intro hx; obtain ⟨k, _, rfl⟩ := hcur_sub x hx; exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩; exact hcur_in k (Nat.zero_testBit _)
  | succ fuel ih =>
    intro b a cur acc hblt hcnt ha hcur_in hnd hcur_sub
    unfold enumRep
    by_cases hb0 : b = 0
    · subst hb0; rw [if_pos (by simp)]
      refine ⟨cur, by simp, ?_⟩
      have hnd_F : ((List.finRange 6).map F).Nodup := by
        rw [List.nodup_map_iff_inj_on (List.nodup_finRange 6)]
        intro k1 _ k2 _ heq
        have b1 := hF.bucket k1; have b2 := hF.bucket k2
        rw [heq] at b1; exact Fin.ext (b1.symm.trans b2)
      rw [List.perm_ext_iff_of_nodup hnd hnd_F]
      intro x; simp only [List.mem_map, List.mem_finRange, true_and]
      constructor
      · intro hx; obtain ⟨k, _, rfl⟩ := hcur_sub x hx; exact ⟨k, rfl⟩
      · rintro ⟨k, rfl⟩; exact hcur_in k (Nat.zero_testBit _)
    · rw [if_neg (by simp [hb0])]
      have hlb := lowBit_spec hb0 hblt
      set k := piv6 (b ^^^ (b &&& (b - 1)))
      let kf : Fin 6 := ⟨k, hlb.1⟩
      set fi0 := F kf
      have hfi0_lt : fi0 < 344 := hF.lt344 kf
      have hfi0_b : fiToLB fi0 / 64 = k := hF.bucket kf
      set bi0 := fiToLB fi0 % 64
      have hbi0_lt : bi0 < if k < 2 then 60 else 56 := by
        have hsp := fiToLB_mod_lt hfi0_lt; rwa [hfi0_b] at hsp
      have hbi0_60 : bi0 < 60 := by split_ifs at hbi0_lt <;> omega
      have hdm : 64 * k + bi0 = fiToLB fi0 := by
        have := Nat.div_add_mod (fiToLB fi0) 64; omega
      have hfi0_eq : bOff k + bi0 = fi0 := by
        rw [← hfi0_b]; exact bOff_add_mod hfi0_lt
      have hc_lt : ((a >>> (64 * k)) &&& bMask k) < 2^60 :=
        lt_of_le_of_lt Nat.and_le_right (bMask_lt60 k)
      have hc_cnt : (List.range 60).countP (fun j => ((a >>> (64 * k)) &&& bMask k).testBit j) ≤ 61 :=
        le_trans List.countP_le_length (by simp)
      have hc_bit : ((a >>> (64 * k)) &&& bMask k).testBit bi0 = true := by
        rw [Nat.testBit_land, Nat.testBit_shiftRight, hdm, ha kf hlb.2, bMask_testBit hbi0_lt]; rfl
      set b' := b ^^^ (1 <<< k)
      set a' := a &&& ((disjTab384 >>> (384 * fiToLB fi0)) &&& mask384)
      have hb'_lt : b' < 64 := lt_two_pow_of_testBit (n := 6) fun j hj => by
        dsimp only [b']
        rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (show b < 2^6 by omega) (Nat.pow_le_pow_right (by omega) hj)),
            decide_eq_false (by omega)]; rfl
      have hb'_cnt : (List.range 60).countP (fun j => b'.testBit j) ≤ fuel := by
        dsimp only [b']; have := countP_xor_bit (by omega : k < 60) hlb.2; omega
      have ha' : ∀ k' : Fin 6, b'.testBit k'.val = true → a'.testBit (fiToLB (F k')) = true := by
        intro k' hk'
        dsimp only [b'] at hk'
        rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at hk'
        have hne : k ≠ k'.val := by
          intro heq; rw [heq, decide_eq_true rfl] at hk'
          have : b.testBit k'.val = true := by rw [← heq]; exact hlb.2
          rw [this] at hk'; cases hk'
        rw [decide_eq_false hne, Bool.xor_false] at hk'
        have hne_f : kf ≠ k' := fun h => hne (congrArg Fin.val h)
        have hlt384 : fiToLB (F k') < 384 := (fiToLB_spec (hF.lt344 k')).1
        dsimp only [a']
        rw [Nat.testBit_land, Nat.testBit_land, ha k' hk', hF.disj kf k' hne_f,
            show mask384 = 2^384 - 1 by simp [mask384, Nat.shiftLeft_eq],
            Nat.testBit_two_pow_sub_one, decide_eq_true hlt384]; rfl
      have hcur'_in : ∀ k' : Fin 6, b'.testBit k'.val = false → F k' ∈ fi0 :: cur := by
        intro k' hk'
        dsimp only [b'] at hk'
        rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at hk'
        by_cases heq : k = k'.val
        · have : kf = k' := Fin.ext heq
          subst this; exact List.mem_cons_self
        · rw [decide_eq_false heq, Bool.xor_false] at hk'
          exact List.mem_cons_of_mem _ (hcur_in k' hk')
      have hfi0_ni : fi0 ∉ cur := fun hmem => by
        obtain ⟨k', hk'f, heq⟩ := hcur_sub fi0 hmem
        have hkeq : kf = k' := by
          have b1 := hF.bucket kf; have b2 := hF.bucket k'
          change F kf = F k' at heq
          rw [heq] at b1; exact Fin.ext (b1.symm.trans b2)
        subst hkeq; rw [hlb.2] at hk'f; cases hk'f
      have hnd' : (fi0 :: cur).Nodup := List.nodup_cons.mpr ⟨hfi0_ni, hnd⟩
      have hcur'_sub : ∀ x ∈ fi0 :: cur, ∃ k' : Fin 6, b'.testBit k'.val = false ∧ x = F k' := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · refine ⟨kf, ?_, rfl⟩
          dsimp only [b']
          rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true rfl, hlb.2]; rfl
        · obtain ⟨k', hk'f, rfl⟩ := hcur_sub x hx'
          have hne : k ≠ k'.val := fun h => by rw [← h, hlb.2] at hk'f; cases hk'f
          refine ⟨k', ?_, rfl⟩
          dsimp only [b']
          rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_false hne, Bool.xor_false]
          exact hk'f
      have hloop : ∀ lf m ac', m < 2^60 → (List.range 60).countP (fun j => m.testBit j) ≤ lf →
          m.testBit bi0 = true →
          ∃ L ∈ enumLoop (fun fi ac =>
            let lb := fiToLB fi
            let di := (disjTab384 >>> (384 * lb)) &&& mask384
            enumRep disjTab384 (fuel + 1) b' (a &&& di) (fi :: cur) ac) (bOff k) lf m ac',
            L.Perm ((List.finRange 6).map F) := by
        intro lf
        induction lf with
        | zero =>
          intro m _ _ hcm hmb
          have hpos : 0 < (List.range 60).countP (fun j => m.testBit j) :=
            List.countP_pos_iff.mpr ⟨bi0, List.mem_range.mpr hbi0_60, hmb⟩
          omega
        | succ lf ihl =>
          intro m ac' hmlt hcm hmb
          have hmne : m ≠ 0 := fun h => by rw [h, Nat.zero_testBit] at hmb; cases hmb
          unfold enumLoop; rw [if_neg (by simp [hmne])]
          have hp6 := piv6_spec hmne (lt_trans hmlt (by norm_num))
          set bi := piv6 m
          have hbi60 : bi < 60 := by
            by_contra hge
            have := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hmlt (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
            rw [hp6.2.1] at this; cases this
          by_cases heq : bi = bi0
          · dsimp only; rw [heq, hfi0_eq]
            obtain ⟨L', hL'm, hL'p⟩ := ih b' a' (fi0 :: cur) ac' hb'_lt hb'_cnt ha' hcur'_in hnd' hcur'_sub
            exact ⟨L', enumLoop_mono _ (fun _ ac y hy => enumRep_mono _ _ _ _ _ ac y hy) _ _ _ _ L' hL'm, hL'p⟩
          · have hm'_lt : m ^^^ (1 <<< bi) < 2^60 := lt_two_pow_of_testBit fun j hj => by
              rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
                  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hmlt (Nat.pow_le_pow_right (by omega) hj)),
                  decide_eq_false (by omega)]; rfl
            have hcnt' := countP_xor_bit hbi60 hp6.2.1
            have hm'_bi0 : (m ^^^ (1 <<< bi)).testBit bi0 = true := by
              rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
                  decide_eq_false heq, Bool.xor_false]; exact hmb
            exact ihl _ _ hm'_lt (by omega) hm'_bi0
      exact hloop 61 ((a >>> (64 * k)) &&& bMask k) acc hc_lt hc_cnt hc_bit

lemma rawLeavesAux_complete (orbs : List (Nat × Nat × Nat)) {F : Fin 6 → Nat} (hF : ValidOF F)
    {k0 : Fin 6} {oi0 : Nat} (hoi0_lt : oi0 < orbs.length)
    (hrep : F k0 = (orbs.getD oi0 (0, 0, 0)).2.1)
    (hprev : ∀ n < oi0, ∀ k : Fin 6, (orbs.getD n (0, 0, 0)).2.2.testBit (F k) = false) :
    ∃ L ∈ rawLeavesAux orbs, L.Perm ((List.finRange 6).map F) := by
  let step : Nat × List (List Nat) → Nat × Nat × Nat → Nat × List (List Nat) :=
    fun (allowed, acc) (_, rep, orbMask) =>
      let rlb := fiToLB rep
      let rkm := rlb / 64
      let initA := allowed &&& ((disjTab384 >>> (384 * rlb)) &&& mask384)
      let leaves := (enumRep disjTab384 7 (63 ^^^ (1 <<< rkm)) initA [rep] []).reverse
      (allowed &&& (mask384 ^^^ toLaneMask orbMask), acc ++ leaves)
  have hrl_eq : rawLeavesAux orbs = (orbs.foldl step (full384, [])).2 := by unfold rawLeavesAux; rfl
  rw [hrl_eq]
  have hstep_mono : ∀ (l : List (Nat × Nat × Nat)) (st : Nat × List (List Nat)) (x : List Nat),
      x ∈ st.2 → x ∈ (l.foldl step st).2 := by
    intro l
    induction l with
    | nil => intro _ _ hx; exact hx
    | cons o os ih =>
      intro st x hx; rw [List.foldl_cons]
      exact ih _ x (List.mem_append_left _ hx)
  have hpref : ∀ (n : Nat), n ≤ oi0 →
      ∀ k : Fin 6, ((orbs.take n).foldl step (full384, [])).1.testBit (fiToLB (F k)) = true := by
    intro n
    induction n with
    | zero =>
      intro _ k
      exact full384_spec.2.2 (F k) (hF.lt344 k)
    | succ n ih =>
      intro hn k
      have htake : orbs.take (n + 1) = orbs.take n ++ [orbs[n]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [step]
      have hlt384 : fiToLB (F k) < 384 := (fiToLB_spec (hF.lt344 k)).1
      rw [Nat.testBit_land, Nat.testBit_xor, ih (by omega) k,
          show mask384 = 2^384 - 1 by simp [mask384, Nat.shiftLeft_eq],
          Nat.testBit_two_pow_sub_one, decide_eq_true hlt384,
          testBit_toLaneMask _ (hF.lt344 k)]
      have hfalse : (orbs[n]'(by omega)).2.2.testBit (F k) = false := by
        rw [← List.getD_eq_getElem orbs (0, 0, 0) (by omega)]
        exact hprev n (by omega) k
      rw [hfalse]; rfl
  have hsplit : orbs = orbs.take oi0 ++ orbs[oi0]'hoi0_lt :: orbs.drop (oi0 + 1) := by
    conv_lhs => rw [← List.take_append_drop oi0 orbs]
    rw [List.drop_eq_getElem_cons hoi0_lt]
  rw [hsplit, List.foldl_append, List.foldl_cons]
  have hrep_eq : (orbs[oi0]'hoi0_lt).2.1 = F k0 := by
    rw [← List.getD_eq_getElem orbs (0, 0, 0) hoi0_lt]; exact hrep.symm
  let b0 := 63 ^^^ (1 <<< k0.val)
  have hb0_lt : b0 < 64 := lt_two_pow_of_testBit (n := 6) fun j hj => by
    dsimp only [b0]
    rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
        show (63 : Nat) = 2^6 - 1 by rfl, Nat.testBit_two_pow_sub_one,
        decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
  have hb0_tb : ∀ k : Fin 6, b0.testBit k.val = decide (k ≠ k0) := fun k => by
    dsimp only [b0]
    rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
        show (63 : Nat) = 2^6 - 1 by rfl, Nat.testBit_two_pow_sub_one, decide_eq_true k.isLt]
    by_cases h : k0.val = k.val
    · rw [decide_eq_true h, decide_eq_false (by intro hne; exact hne (Fin.ext h.symm))]; rfl
    · rw [decide_eq_false h, decide_eq_true (by intro heq; exact h (congrArg Fin.val heq.symm))]; rfl
  have hb0_cnt : (List.range 60).countP (fun j => b0.testBit j) ≤ 6 := by
    dsimp only [b0]
    have h63 : (List.range 60).countP (fun j => (63 : Nat).testBit j) = 6 := by decide
    have := countP_xor_bit (x := 63) (i := k0.val) (by omega)
      (by rw [show (63 : Nat) = 2^6 - 1 by rfl, Nat.testBit_two_pow_sub_one, decide_eq_true k0.isLt])
    omega
  let initA := ((orbs.take oi0).foldl step (full384, [])).1 &&& ((disjTab384 >>> (384 * fiToLB (F k0))) &&& mask384)
  have ha0 : ∀ k : Fin 6, b0.testBit k.val = true → initA.testBit (fiToLB (F k)) = true := by
    intro k hk
    rw [hb0_tb k, decide_eq_true_eq] at hk
    have hlt384 : fiToLB (F k) < 384 := (fiToLB_spec (hF.lt344 k)).1
    dsimp only [initA]
    rw [Nat.testBit_land, Nat.testBit_land, hpref oi0 le_rfl k,
        hF.disj k0 k hk.symm,
        show mask384 = 2^384 - 1 by simp [mask384, Nat.shiftLeft_eq],
        Nat.testBit_two_pow_sub_one, decide_eq_true hlt384]; rfl
  obtain ⟨L, hLm, hLp⟩ := enumRep_complete hF 6 b0 initA [F k0] [] hb0_lt hb0_cnt ha0
    (fun k hk => by
      rw [hb0_tb k, decide_eq_false_iff_not, not_not] at hk; subst hk; exact List.mem_cons_self)
    (List.nodup_singleton _)
    (fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx
      exact ⟨k0, by rw [hb0_tb k0]; simp, rfl⟩)
  refine ⟨L, hstep_mono _ _ L ?_, hLp⟩
  dsimp only [step]
  apply List.mem_append_right
  rw [List.mem_reverse, hrep_eq, hF.bucket k0]
  exact hLm

lemma rawLeaves_complete {cov : Cover6} {k0 : Fin 6}
    (hrep : bucketF0 cov k0 = (getRowOrbs.getD (orbIdx (bucketF0 cov k0)) (0, 0, 0)).2.1)
    (hmin_orb : ∀ k : Fin 6, orbIdx (bucketF0 cov k0) ≤ orbIdx (bucketF0 cov k)) :
    ∃ L ∈ rawLeaves, L.Perm ((List.finRange 6).map (bucketF0 cov)) := by
  have hF := bucketF0_valid cov
  have hoi0_lt := (orbIdx_spec (hF.lt344 k0)).1
  unfold rawLeaves
  exact rawLeavesAux_complete getRowOrbs hF hoi0_lt hrep fun n hn k => by
    apply Bool.eq_false_iff.mpr; intro hbit
    have := (orbIdx_spec (hF.lt344 k)).2.2 n (lt_trans hn hoi0_lt) hbit
    have := hmin_orb k; omega

-- ============================================================
-- 10. runBatch, runAll, noViableTriple, checkMaster & Final Theorem
-- ============================================================

def runBatch (dTab c09 c014 bpTab pmTab t1 t2 rkTab oTab blT : Nat) (slTabs : List Nat) :
    List (List Nat) → Nat → List (List Nat) → Option (List (List Nat))
  | [], cert, v => if cert == 1 then some v else none
  | F0 :: rest, cert, v =>
    let mode := cert % 5
    let cert' := cert / 5
    if mode == 4 then
      let pi := cert' % 48
      if isKilledBy rkTab oTab blT slTabs F0 pi then
        runBatch dTab c09 c014 bpTab pmTab t1 t2 rkTab oTab blT slTabs rest (cert' / 48) v
      else none
    else if mode == 3 then
      runBatch dTab c09 c014 bpTab pmTab t1 t2 rkTab oTab blT slTabs rest cert' (F0 :: v)
    else
      let f0' :=
        if mode == 0 then F0
        else if mode == 1 then F0.map fun fi => (t1 >>> (9 * fi)) &&& 511
        else F0.map fun fi => (t2 >>> (9 * fi)) &&& 511
      let a9 := f0'.foldl (fun a fi => a &&& (c09 >>> (384 * fiToLB fi))) full384
      let a14 := f0'.foldl (fun a fi => a &&& (c014 >>> (384 * fiToLB fi))) full384
      let cert'' := checkSWAR dTab c09 c014 bpTab pmTab 120 0 0 mask36 a9 0 mask36 a14 0 cert'
      if cert'' == 0 then none
      else runBatch dTab c09 c014 bpTab pmTab t1 t2 rkTab oTab blT slTabs rest cert'' v

def runAll (dTab c09 c014 bpTab pmTab t1 t2 rkTab oTab blT : Nat) (slTabs : List Nat) :
    List (List Nat) → List Nat → List (List Nat) → Option (List (List Nat))
  | [], [], v => some v
  | ls, c :: cs, v =>
    match runBatch dTab c09 c014 bpTab pmTab t1 t2 rkTab oTab blT slTabs (ls.take 10) c v with
    | none => none
    | some v' => runAll dTab c09 c014 bpTab pmTab t1 t2 rkTab oTab blT slTabs (ls.drop 10) cs v'
  | _, _, _ => none

def actFactorList (oTab blT ltPack : Nat) (F : List Nat) : List Nat :=
  sort6 (F.map fun fi => ofs0IdxPack blT (applyLabPack ltPack ((oTab >>> (60 * fi)) &&& mask60)))

def compatPair (cTab : Nat) (F1 F2 : List Nat) : Bool :=
  F1.all fun f1 =>
    let row := cTab >>> (384 * fiToLB f1)
    F2.all fun f2 => row.testBit (fiToLB f2)

def dedupLists : List (List Nat) → List (List Nat)
  | [] => []
  | x :: xs => if xs.contains x then dedupLists xs else x :: dedupLists xs

def noViableTriple (c09 c014 oTab blT : Nat) (slTabs : List Nat) (v8 : List (List Nat)) : Bool :=
  let vAll := dedupLists (v8.flatMap fun F => slTabs.map fun lt => actFactorList oTab blT lt F)
  v8.all fun F0 =>
    let c9 := vAll.filter fun F9 => compatPair c09 F0 F9
    let c14 := vAll.filter fun F14 => compatPair c014 F0 F14
    c9.all fun F9 => c14.all fun F14 => !compatPair c09 F9 F14

def checkMaster (chunks : List Nat) : Bool :=
  match runAll disjTab384 c09Tab384 c014Tab384 byPtTab384 ptMaskTab384
      tau1Tab tau2Tab rowKeyTab ofs0Tab bl0Tab stabLabTabs rawLeaves chunks [] with
  | none => false
  | some v8 => noViableTriple c09Tab384 c014Tab384 ofs0Tab bl0Tab stabLabTabs v8

lemma goodHalf_init {F : Fin 6 → Nat} (hF : ValidOF F) : GoodHalf F mask36 full384 0 :=
  ⟨full384_spec.1, full384_spec.2.1, by rw [B384_eq]; norm_num,
   fun _ _ => Or.inl (by simp [laneOf]), fun _ _ h => by simp [laneOf] at h,
   fun k _ => full384_spec.2.2 (F k) (hF.lt344 k),
   fun _ _ _ _ h => by simp [laneOf] at h⟩

lemma goodHalf_fold_other {F : Fin 6 → Nat} {r i : Nat} (cTab : Nat) :
    ∀ (fs : List Nat) (a : Nat), GoodHalf F r a i →
      (∀ fi ∈ fs, ∀ k : Fin 6, (cTab >>> (384 * fiToLB fi)).testBit (fiToLB (F k)) = true) →
      GoodHalf F r (fs.foldl (fun acc fi => acc &&& (cTab >>> (384 * fiToLB fi))) a) i := by
  intro fs
  induction fs with
  | nil => intro _ hG _; exact hG
  | cons fi rest ih =>
    intro a hG hall
    rw [List.foldl_cons]
    exact ih _ (goodHalf_step_other hG (hall fi (by simp))) (fun f hf => hall f (by simp [hf]))

lemma runBatch_mono (dTab c09 c014 bpTab pmTab t1 t2 rkTab oTab blT : Nat) (slTabs : List Nat) :
    ∀ ls cert v vOut,
      runBatch dTab c09 c014 bpTab pmTab t1 t2 rkTab oTab blT slTabs ls cert v = some vOut →
      ∀ x ∈ v, x ∈ vOut := by
  intro ls
  induction ls with
  | nil =>
    intro cert v vOut h x hx; unfold runBatch at h
    split_ifs at h; cases h; exact hx
  | cons F0 rest ih =>
    intro cert v vOut h x hx
    unfold runBatch at h; dsimp only at h
    by_cases hm4 : (cert % 5 == 4) = true
    · rw [if_pos hm4] at h
      by_cases hk : isKilledBy rkTab oTab blT slTabs F0 (cert / 5 % 48) = true
      · rw [if_pos hk] at h; exact ih _ _ _ h x hx
      · rw [if_neg hk] at h; cases h
    · rw [if_neg hm4] at h
      by_cases hm3 : (cert % 5 == 3) = true
      · rw [if_pos hm3] at h; exact ih _ _ _ h x (List.mem_cons_of_mem _ hx)
      · rw [if_neg hm3] at h
        by_cases hc : (checkSWAR dTab c09 c014 bpTab pmTab 120 0 0 mask36
          ((if cert % 5 == 0 then F0 else if cert % 5 == 1 then F0.map fun fi => (t1 >>> (9 * fi)) &&& 511
            else F0.map fun fi => (t2 >>> (9 * fi)) &&& 511).foldl (fun a fi => a &&& (c09 >>> (384 * fiToLB fi))) full384) 0
          mask36
          ((if cert % 5 == 0 then F0 else if cert % 5 == 1 then F0.map fun fi => (t1 >>> (9 * fi)) &&& 511
            else F0.map fun fi => (t2 >>> (9 * fi)) &&& 511).foldl (fun a fi => a &&& (c014 >>> (384 * fiToLB fi))) full384) 0
          (cert / 5) == 0) = true
        · rw [if_pos hc] at h; cases h
        · rw [if_neg hc] at h; exact ih _ _ _ h x hx

lemma runBatch_sound {cov : Cover6}
    (hmin : ∀ pi : Fin 48, keyVal (coverKeyList cov) ≤ keyVal (coverKeyList (permCover6 (stabPerm pi) cov))) :
    ∀ ls cert v vOut,
      runBatch disjTab384 c09Tab384 c014Tab384 byPtTab384 ptMaskTab384
        tau1Tab tau2Tab rowKeyTab ofs0Tab bl0Tab stabLabTabs ls cert v = some vOut →
      ∀ F0 ∈ ls, F0.Perm ((List.finRange 6).map (bucketF0 cov)) → F0 ∈ vOut := by
  intro ls
  induction ls with
  | nil => intro _ _ _ _ _ h; cases h
  | cons head rest ih =>
    intro cert v vOut h F0 hmem hperm
    rcases List.mem_cons.mp hmem with rfl | hrest
    · unfold runBatch at h; dsimp only at h
      set mode := cert % 5
      set cert' := cert / 5
      by_cases hm4 : mode = 4
      · rw [if_pos (beq_iff_eq.mpr hm4)] at h
        have hkill := isKilledBy_false_of_minimizer hmin hperm (Nat.mod_lt cert' (by omega))
        rw [hkill] at h; simp at h
      · rw [if_neg (by simp [hm4])] at h
        by_cases hm3 : mode = 3
        · rw [if_pos (beq_iff_eq.mpr hm3)] at h
          exact runBatch_mono _ _ _ _ _ _ _ _ _ _ _ rest cert' (F0 :: v) vOut h F0 List.mem_cons_self
        · rw [if_neg (by simp [hm3])] at h
          set f0' := if mode == 0 then F0
            else if mode == 1 then F0.map fun fi => (tau1Tab >>> (9 * fi)) &&& 511
            else F0.map fun fi => (tau2Tab >>> (9 * fi)) &&& 511
          let cov' : Cover6 := if mode == 0 then cov
            else if mode == 1 then permCover6 tau1Perm cov
            else permCover6 tau2Perm cov
          have hf0'_sub : ∀ fi ∈ f0', ∃ k : Fin 6, bucketF0 cov' k = fi := by
            intro fi hfi
            by_cases hm0 : mode = 0
            · have hf0_eq : f0' = F0 := by dsimp only [f0']; rw [if_pos (beq_iff_eq.mpr hm0)]
              have hc_eq : cov' = cov := by dsimp only [cov']; rw [if_pos (beq_iff_eq.mpr hm0)]
              rw [hf0_eq] at hfi; rw [hc_eq]
              have := hperm.mem_iff.mp hfi; rcases List.mem_map.mp this with ⟨k, _, rfl⟩; exact ⟨k, rfl⟩
            · by_cases hm1 : mode = 1
              · have hf0_eq : f0' = F0.map fun x => (tau1Tab >>> (9 * x)) &&& 511 := by
                  dsimp only [f0']; rw [if_neg (by simp [hm0]), if_pos (beq_iff_eq.mpr hm1)]
                have hc_eq : cov' = permCover6 tau1Perm cov := by
                  dsimp only [cov']; rw [if_neg (by simp [hm0]), if_pos (beq_iff_eq.mpr hm1)]
                rw [hf0_eq] at hfi; rw [hc_eq]
                rcases List.mem_map.mp hfi with ⟨x, hx, rfl⟩
                have := hperm.mem_iff.mp hx; rcases List.mem_map.mp this with ⟨k', _, rfl⟩
                rw [tau1Tab, packRowPerm_getD ((bucketF0_valid cov).lt344 k')]
                exact (bucketF0_stab_act (permOfList_matches tau1List tau1_isStab)
                  (permOfList_fix_e0 tau1List tau1_isStab) cov _).mpr ⟨k', rfl⟩
              · have hf0_eq : f0' = F0.map fun x => (tau2Tab >>> (9 * x)) &&& 511 := by
                  dsimp only [f0']; rw [if_neg (by simp [hm0]), if_neg (by simp [hm1])]
                have hc_eq : cov' = permCover6 tau2Perm cov := by
                  dsimp only [cov']; rw [if_neg (by simp [hm0]), if_neg (by simp [hm1])]
                rw [hf0_eq] at hfi; rw [hc_eq]
                rcases List.mem_map.mp hfi with ⟨x, hx, rfl⟩
                have := hperm.mem_iff.mp hx; rcases List.mem_map.mp this with ⟨k', _, rfl⟩
                rw [tau2Tab, packRowPerm_getD ((bucketF0_valid cov).lt344 k')]
                exact (bucketF0_stab_act (permOfList_matches tau2List tau2_isStab)
                  (permOfList_fix_e0 tau2List tau2_isStab) cov _).mpr ⟨k', rfl⟩
          set cov9 := permCover6 rhoPerm⁻¹ cov'
          set cov14 := permCover6 rhoPerm cov'
          have h914 : ∀ k1 k2 : Fin 6,
              (c09Tab384 >>> (384 * fiToLB (bucketF0 cov9 k1))).testBit (fiToLB (bucketF0 cov14 k2)) = true := fun k1 k2 => by
            have := cover_compat09 cov9 k1 k2
            rwa [permCover6_mul, rhoPerm_inv_sq] at this
          have h149 : ∀ k1 k2 : Fin 6,
              (c014Tab384 >>> (384 * fiToLB (bucketF0 cov14 k1))).testBit (fiToLB (bucketF0 cov9 k2)) = true := fun k1 k2 => by
            have := cover_compat014 cov14 k1 k2
            rwa [permCover6_mul, rhoPerm_sq_eq_inv] at this
          have hG9 : GoodHalf (bucketF0 cov9) mask36
              (f0'.foldl (fun a fi => a &&& (c09Tab384 >>> (384 * fiToLB fi))) full384) 0 :=
            goodHalf_fold_other c09Tab384 f0' full384 (goodHalf_init (bucketF0_valid cov9)) fun fi hfi k => by
              obtain ⟨k0, rfl⟩ := hf0'_sub fi hfi; exact cover_compat09 cov' k0 k
          have hG14 : GoodHalf (bucketF0 cov14) mask36
              (f0'.foldl (fun a fi => a &&& (c014Tab384 >>> (384 * fiToLB fi))) full384) 0 :=
            goodHalf_fold_other c014Tab384 f0' full384 (goodHalf_init (bucketF0_valid cov14)) fun fi hfi k => by
              obtain ⟨k0, rfl⟩ := hf0'_sub fi hfi; exact cover_compat014 cov' k0 k
          have hzero := checkSWAR_sound (bucketF0_valid cov9) (bucketF0_valid cov14) h914 h149
            120 0 0 mask36 _ 0 mask36 _ 0 cert' hG9 hG14 (fun h => by cases h) (fun h => absurd rfl h)
          change (if checkSWAR disjTab384 c09Tab384 c014Tab384 byPtTab384 ptMaskTab384 120 0 0 mask36
            (f0'.foldl (fun a fi => a &&& (c09Tab384 >>> (384 * fiToLB fi))) full384) 0 mask36
            (f0'.foldl (fun a fi => a &&& (c014Tab384 >>> (384 * fiToLB fi))) full384) 0 cert' == 0 then none else _) = some vOut at h
          rw [hzero] at h; simp at h
    · unfold runBatch at h; dsimp only at h
      by_cases hm4 : (cert % 5 == 4) = true
      · rw [if_pos hm4] at h
        by_cases hk : isKilledBy rowKeyTab ofs0Tab bl0Tab stabLabTabs head (cert / 5 % 48) = true
        · rw [if_pos hk] at h; exact ih _ _ _ h F0 hrest hperm
        · rw [if_neg hk] at h; cases h
      · rw [if_neg hm4] at h
        by_cases hm3 : (cert % 5 == 3) = true
        · rw [if_pos hm3] at h; exact ih _ _ _ h F0 hrest hperm
        · rw [if_neg hm3] at h
          by_cases hc : (checkSWAR disjTab384 c09Tab384 c014Tab384 byPtTab384 ptMaskTab384 120 0 0 mask36
            ((if cert % 5 == 0 then head else if cert % 5 == 1 then head.map fun fi => (tau1Tab >>> (9 * fi)) &&& 511
              else head.map fun fi => (tau2Tab >>> (9 * fi)) &&& 511).foldl (fun a fi => a &&& (c09Tab384 >>> (384 * fiToLB fi))) full384) 0
            mask36
            ((if cert % 5 == 0 then head else if cert % 5 == 1 then head.map fun fi => (tau1Tab >>> (9 * fi)) &&& 511
              else head.map fun fi => (tau2Tab >>> (9 * fi)) &&& 511).foldl (fun a fi => a &&& (c014Tab384 >>> (384 * fiToLB fi))) full384) 0
            (cert / 5) == 0) = true
          · rw [if_pos hc] at h; cases h
          · rw [if_neg hc] at h; exact ih _ _ _ h F0 hrest hperm

lemma runAll_mono (dTab c09 c014 bpTab pmTab t1 t2 rkTab oTab blT : Nat) (slTabs : List Nat) :
    ∀ cs ls v vOut,
      runAll dTab c09 c014 bpTab pmTab t1 t2 rkTab oTab blT slTabs ls cs v = some vOut →
      ∀ x ∈ v, x ∈ vOut := by
  intro cs
  induction cs with
  | nil =>
    intro ls v vOut h x hx
    cases ls with
    | nil => unfold runAll at h; cases h; exact hx
    | cons _ _ => unfold runAll at h; cases h
  | cons c cs ih =>
    intro ls v vOut h x hx
    simp only [runAll] at h
    cases hb : runBatch dTab c09 c014 bpTab pmTab t1 t2 rkTab oTab blT slTabs (ls.take 10) c v with
    | none => rw [hb] at h; cases h
    | some v' =>
      rw [hb] at h
      exact ih _ _ _ h x (runBatch_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb x hx)

lemma runAll_sound {cov : Cover6}
    (hmin : ∀ pi : Fin 48, keyVal (coverKeyList cov) ≤ keyVal (coverKeyList (permCover6 (stabPerm pi) cov))) :
    ∀ cs ls v vOut,
      runAll disjTab384 c09Tab384 c014Tab384 byPtTab384 ptMaskTab384
        tau1Tab tau2Tab rowKeyTab ofs0Tab bl0Tab stabLabTabs ls cs v = some vOut →
      ∀ F0 ∈ ls, F0.Perm ((List.finRange 6).map (bucketF0 cov)) → F0 ∈ vOut := by
  intro cs
  induction cs with
  | nil =>
    intro ls v vOut h F0 hmem
    cases ls with
    | nil => cases hmem
    | cons _ _ => unfold runAll at h; cases h
  | cons c cs ih =>
    intro ls v vOut h F0 hmem hperm
    simp only [runAll] at h
    cases hb : runBatch disjTab384 c09Tab384 c014Tab384 byPtTab384 ptMaskTab384
        tau1Tab tau2Tab rowKeyTab ofs0Tab bl0Tab stabLabTabs (ls.take 10) c v with
    | none => rw [hb] at h; cases h
    | some v' =>
      rw [hb] at h
      have hsp : ls = ls.take 10 ++ ls.drop 10 := (List.take_append_drop 10 ls).symm
      rw [hsp, List.mem_append] at hmem
      rcases hmem with htake | hdrop
      · have hv' := runBatch_sound hmin _ _ _ _ hb F0 htake hperm
        exact runAll_mono _ _ _ _ _ _ _ _ _ _ _ cs _ _ _ h F0 hv'
      · exact ih _ _ _ h F0 hdrop hperm

lemma mem_dedupLists {x : List Nat} : ∀ l : List (List Nat), x ∈ dedupLists l ↔ x ∈ l := by
  intro l
  induction l with
  | nil => simp [dedupLists]
  | cons a as ih =>
    unfold dedupLists
    by_cases ha : as.contains a = true
    · rw [if_pos ha, ih]
      have ham : a ∈ as := List.contains_iff_mem.mp ha
      exact ⟨fun h => List.mem_cons_of_mem _ h, fun h => (List.mem_cons.mp h).elim (fun h1 => h1 ▸ ham) id⟩
    · rw [if_neg ha, List.mem_cons, List.mem_cons, ih]

lemma exists_in_v8 (chunks : List Nat) (v8 : List (List Nat))
    (hrun : runAll disjTab384 c09Tab384 c014Tab384 byPtTab384 ptMaskTab384
      tau1Tab tau2Tab rowKeyTab ofs0Tab bl0Tab stabLabTabs rawLeaves chunks [] = some v8)
    (cov : Cover6) :
    ∃ pi0 : Fin 48, ∃ F0 ∈ v8,
      F0.Perm ((List.finRange 6).map (bucketF0 (permCover6 (stabPerm pi0) cov))) := by
  obtain ⟨pi0, hmin, k0, hrep, hmin_orb⟩ := exists_minimizer cov
  obtain ⟨F0, hF0_raw, hF0_perm⟩ := rawLeaves_complete hrep hmin_orb
  exact ⟨pi0, F0, runAll_sound hmin chunks rawLeaves [] v8 hrun F0 hF0_raw hF0_perm, hF0_perm⟩

lemma exists_in_vAll (chunks : List Nat) (v8 : List (List Nat))
    (hrun : runAll disjTab384 c09Tab384 c014Tab384 byPtTab384 ptMaskTab384
      tau1Tab tau2Tab rowKeyTab ofs0Tab bl0Tab stabLabTabs rawLeaves chunks [] = some v8)
    (cov : Cover6) :
    ∃ F ∈ dedupLists (v8.flatMap fun G => stabLabTabs.map fun lt => actFactorList ofs0Tab bl0Tab lt G),
      F.Perm ((List.finRange 6).map (bucketF0 cov)) := by
  obtain ⟨pi0, L, hL_v8, hL_perm⟩ := exists_in_v8 chunks v8 hrun cov
  have hfix_inv : mapEqv (stabPerm pi0)⁻¹ (decEdge 0) = decEdge 0 := by
    have h1 := stabPerm_fix pi0
    have h2 : (mapEqv (stabPerm pi0)).symm (decEdge 0) = decEdge 0 :=
      (mapEqv (stabPerm pi0)).symm_apply_eq.mpr h1.symm
    exact h2
  obtain ⟨pi1, hpi1⟩ := exists_stabPerm_of_fix hfix_inv
  have hlt_eq : stabLabTabs.getD pi1.val 0 = packDC 6 7 (permLabTable (stabPerms.getD pi1.val [])) := by
    unfold stabLabTabs
    rw [getD_map_of_lt _ stabPerms [] 0 (by rw [stabPerms_len]; exact pi1.isLt)]
  have hlt_mem : stabLabTabs.getD pi1.val 0 ∈ stabLabTabs := by
    rw [List.getD_eq_getElem _ _ (by unfold stabLabTabs; simp [stabPerms_len])]
    exact List.getElem_mem _
  let F := actFactorList ofs0Tab bl0Tab (stabLabTabs.getD pi1.val 0) L
  refine ⟨F, (mem_dedupLists _).mpr (List.mem_flatMap.mpr ⟨L, hL_v8, List.mem_map.mpr ⟨_, hlt_mem, rfl⟩⟩), ?_⟩
  have h1 : F.Perm (L.map (actRow (stabPerms.getD pi1.val []))) := by
    dsimp only [F]; unfold actFactorList
    have heq : (L.map fun fi => ofs0IdxPack bl0Tab (applyLabPack (stabLabTabs.getD pi1.val 0) ((ofs0Tab >>> (60 * fi)) &&& mask60))) =
        L.map (actRow (stabPerms.getD pi1.val [])) :=
      List.map_congr_left fun fi _ => by unfold actRow; rw [hlt_eq]
    rw [heq]; exact sort6_perm _
  have h2 : (L.map (actRow (stabPerms.getD pi1.val []))).Perm
      (((List.finRange 6).map (rawF0 (permCover6 (stabPerm pi0) cov))).map (actRow (stabPerms.getD pi1.val []))) :=
    (hL_perm.trans (rawF0_perm_bucketF0 _)).map _
  have h3 : (((List.finRange 6).map (rawF0 (permCover6 (stabPerm pi0) cov))).map (actRow (stabPerms.getD pi1.val []))) =
      (List.finRange 6).map (rawF0 cov) := by
    rw [List.map_map]
    apply List.map_congr_left; intro j _; dsimp only [Function.comp]
    rw [← rawF0_permCover6 (stabPerm_matches pi1) (stabPerm_fix pi1) (permCover6 (stabPerm pi0) cov) j,
        permCover6_mul, hpi1, inv_mul_cancel, permCover6_one]
  exact h1.trans (h2.trans (h3 ▸ (rawF0_perm_bucketF0 cov).symm))

theorem not_hasStarCover_of_master (chunks : List Nat) (hMaster : checkMaster chunks = true) :
    ¬ HasStarCover := by
  intro hSC
  obtain ⟨cov⟩ := hasStarCover_to_cover6 hSC
  unfold checkMaster at hMaster
  cases hrun : runAll disjTab384 c09Tab384 c014Tab384 byPtTab384 ptMaskTab384
      tau1Tab tau2Tab rowKeyTab ofs0Tab bl0Tab stabLabTabs rawLeaves chunks [] with
  | none => rw [hrun] at hMaster; cases hMaster
  | some v8 =>
    rw [hrun] at hMaster
    obtain ⟨pi0, F0, hF0_v8, hF0_perm⟩ := exists_in_v8 chunks v8 hrun cov
    set cov0 := permCover6 (stabPerm pi0) cov
    set cov9 := permCover6 rhoPerm⁻¹ cov0
    set cov14 := permCover6 rhoPerm cov0
    obtain ⟨F9, hF9_all, hF9_perm⟩ := exists_in_vAll chunks v8 hrun cov9
    obtain ⟨F14, hF14_all, hF14_perm⟩ := exists_in_vAll chunks v8 hrun cov14
    have hc09 : compatPair c09Tab384 F0 F9 = true := by
      unfold compatPair
      rw [List.all_eq_true]; intro f1 hf1
      rw [List.all_eq_true]; intro f2 hf2
      rcases List.mem_map.mp (hF0_perm.mem_iff.mp hf1) with ⟨k1, _, rfl⟩
      rcases List.mem_map.mp (hF9_perm.mem_iff.mp hf2) with ⟨k2, _, rfl⟩
      exact cover_compat09 cov0 k1 k2
    have hc014 : compatPair c014Tab384 F0 F14 = true := by
      unfold compatPair
      rw [List.all_eq_true]; intro f1 hf1
      rw [List.all_eq_true]; intro f2 hf2
      rcases List.mem_map.mp (hF0_perm.mem_iff.mp hf1) with ⟨k1, _, rfl⟩
      rcases List.mem_map.mp (hF14_perm.mem_iff.mp hf2) with ⟨k2, _, rfl⟩
      exact cover_compat014 cov0 k1 k2
    have hc914 : compatPair c09Tab384 F9 F14 = true := by
      unfold compatPair
      rw [List.all_eq_true]; intro f1 hf1
      rw [List.all_eq_true]; intro f2 hf2
      rcases List.mem_map.mp (hF9_perm.mem_iff.mp hf1) with ⟨k1, _, rfl⟩
      rcases List.mem_map.mp (hF14_perm.mem_iff.mp hf2) with ⟨k2, _, rfl⟩
      have := cover_compat09 cov9 k1 k2
      rwa [permCover6_mul, rhoPerm_inv_sq] at this
    unfold noViableTriple at hMaster
    simp only [List.all_eq_true, List.mem_filter, Bool.not_eq_true'] at hMaster
    have hcontra := hMaster F0 hF0_v8 F9 ⟨hF9_all, hc09⟩ F14 ⟨hF14_all, hc014⟩
    rw [hc914] at hcontra; cases hcontra


def allChunks : List Nat := [
  0x176de2358eb2dec1d4e964268f6cf24b9b5118e8a551506ed24f563075a2fba01e913bb257c5ff15b80448f7f425773d41dc4e6e429c3410a448da19f4d041c2dfe01568d4b06582cbecd2dd782790150f5ba75998c0891d95c9122f2f3114d8b1a44c30e78f0c39552d6cffbb31b9a031e07a76bdf15282fc3e8cf5f7cc38fcd088de02f9e28d2bdbb0dd14d6aadaacfc7fed61f1bb06fb728e5c41a11e1d9e4f119421b875195d5785226ea5c65dd7225dfb1b765,
  0x2b61a2f46e0af789cc34014e4b1f6ebf13536771a6139facebca54ecd6cae7a4e65aeb5508dd1956cc6295ffdac3bf07f30fb425b10d2361c6b90b2c058035645a9ee01b90fcc7d0076511f1a30802d6d82981bd5e387e4135b591234bf75f40c0f68b4a45d5c5aa7330dcc018d68f931138bc5dfd3e0285cc4c28b86460b3a732157ad31d0c18bb93e705ab2c09deb4269fe1ae55994d3e778f3a31338de472201031aef734ecb1a943ffb68e7e9fe8a672013ec8ba8f530,
  0x800604259d9d0a8a875f69c893be80318d47172536a4fe26e30e97627111f082d8d05fb8a135123ffa31373b618e1695fb802257d9d,
  0x60884cef1d7f7ac6a629d4daf43f58883574e5a4bdd76d0cf821aca939d6c366a29f2d885b7d0153307653749e9cbc6e24e354efd7c0c3a3ca32f477607c196e83aca59ef37c2503127db401783f5010b44734df775a605caa79c123ca994cd6c75b644f16ec3d11a98dbc17ffffac8c413b2c3a0558fc9a9f59a28699f,
  0x2bb616fc04be36513e6999991733ad7d7e19547e0c805ddf3d01f6aebb90257f75e28f7fea68ddf19c5f4fa7ec9f6e734d306bdca067e95256d70e55f72708ae296ebcb3cca87d3d72f77b42208e73f569e00ebe28b0a213e549036f215db45102ad27057dd08728c69d44cb9ebc300c00c73638cfa00295f09a644c9875c66a6fb207b491ac9753c9107c8c975d0e5a2264f,
  0x129e8fbb131a5a178adb09825b039b9880b431f73df02b5de631aa63ad7abf90a76359b3db9b3a18e038993f1e2549acb4480b018793a80bd33121eca75c5c40b4209cb2e655eb5f455b7ad0008de4320d13196c,
  0x103365d6a1e6a0adb26a123532a4643bacecd0066f84a448456805007c87f9f3abfac9ef3a71313331357912a00fe9c27b8441de4eed6757238e0a8dc9a7078b905593ea472f47d60ceb8ce59df8a23906ecc79ff38695cb17c18524a0adb156be45e7cb3a3e4c19cdc770ae3fcd3932d8d35665b1c2a46d4d710a98ad6786ba5a0d0becf653c44211738d421a540a4c5,
  0x340531c90b409e0068b0234cf5f883c132cdb11af5f9dee568c28ff7ac193c0706940167de25117629c79f9734b9abf525364a359a99fbe5f2e3185a5f5b8a8293cf6c70d7400f97f1b4c73686c48a1558fdd90b019daa86aa6168b6fd055257412f722546b96ca5e994c9b320cd10a2551ff6482,
  0x39d3e5f44bc490a01aa9d07b03c16455710bd0b22b67ca32c39a49125cdbdf3c7a81a1d2d8e2dd33827a292aba78faf84c7ae59ff0bfb2d675bb51d84456212bfd5ae3982f40d80d52e7789d87e3a54b6c4d9b2715a60a33cee0437f4654dda0d005a2041666fe7f58f7acd58bfefa63b811c8b1324cdf878816b9a13e5522ce,
  0xdf632172280eaaf5dea2c64bb7717fd2b6e4b61fa98453cd849b0ffb87ef8bc4e26c1a2cfe5d0aed5618d249da8b6878d8f7b80a00539300043cbe171f01047fcd735de25be009555093a689acf40e5b6d39ce328360f2892753a4e3d85bf2981d58a2fdccd1052b0b4544afaeb60f1c8f736b98a2258574ff4099fe499b25db2,
  0x2b8c12b25116ba172d35defee58f67b41daf77d068a97b56a5cf08fa657d3eeea65bbeeacffb75c49138cd2cfce40c1d19ed0968696979b3a714d9ea5fa3032cf9673bdd49f7a43cda0067364c80975ebf512f38080563a3c734003cc4902f75ee12c18b112159fb6072d8998691a9203d80e7b4eb3b,
  0x9a19a7afa6eed73a55d45efa7fe8e6baa5f2874439e3dbf5437f5f21206fcb6320f0061723fc35e1cb00f1dd20d6da6658ac521db6f30b7eb0300ea1a5b6b1ae0b83ca997c112d810b8ac7770bdadaa850db,
  0x262c15e0337b5f40357a59ac3e709404180ac47f081f3678ed346956140ff8efc13fbb774699593006b7b3b869951e85197ebb8667641b52d331421a2970d4d75248f8913ffc548949083ab78da2bb3e50aba16b9a2656dcdf0346528ee3b18b504705e9847bddf82ab6e5135fb75c5228f66fe2f0c76a2e222b9bba1c3b80fe,
  0x8583af13fb7fb49abcd19de9cdcec71c968125a5d00f395dce5a19597ee30a87267b16b75ed2ed2f2de00991fdb36c7c6c9a0902447ea255879923564ed76b82c1d9754ad80adc34066214cc332459d30511fcf2c83332af645786cff6207bced32e73d590234de0f8b43c21cbd6eba36f352dd1f01b275b0d30c0354a5e38ad4a906225b3b1ee9c367b86152c54cfb43d66958117f0e7e37a0f7ca640fb94661a58fa6c,
  0x1dda435860c1e63fb32529a93b64958b4e27d7a4b56f72c9bb7b443673d8f3f5a8c9ee115feb8f7fa86dd682b1eeafd698e95de4947acb5bd0902812cff3ed96f45257736e78e73c42c2f9d8fcad4acf7767fcb05fe018783b2e265da6292e2daeeba05e99008a7ec668698ebc13aa6cb1a98b8a92a0ac592d30d04127d103e78edede7fbdded6af18fd7b38a3a0ba245263090128b3b3ec9d4ec06c33cfc5c24c5c5a681acb6311ccb0,
  0x159a9b4fd907c2143b9c70de87c8477ba60090557df01a902c19bb84e875fc5bf8cce4097b9d87729639a45d4262935b1f923095b0e04bdf5b3a6ba9d9a0f25e6439850f8e352ed3d06b08bb62007b1987877776e7dc718c0bb2a140833fab4f4bb4be2cf47b41a3c3baf94c159ddc3b4ac642e9b944a07023fa,
  0x1d956e4a7f9c4464816acf66e1f1cfc2d647e31e98f18583401ac5d25eaf3112e2d17972e384d64c4e04acdf3356298b106da8929dac164b8c30555259970db5763a0bcd744973e2740452982819d5a9587443ebf6f9cece2dea815d6123a9808bff7e637e921667b72e1916598f92afc7ec16e5f942a637ddb636d52add1af64ba20e063cb0a951d58958719ac544f08e2d67c21fe1d85b1c70f,
  0x8df2ebd1cc9d18df81be1778f42275cb6248c66bab0a6f3c83f87d227935d564647202f8d718a0012a96095529c003b75d30dbbde0536b702b1171630f9e88b71c49cdd6fb8f3e40c19955b5a155d923c3ecb80c256fb5d2444ba75dc15a96b653e4e22ff7d89b68a9dfd5d62466e9b57dd1128294399df22df8182978b04a8756a78d527b37b6a84c,
  0x10ffdb8e5d171252714ef381c27e6a8b3033c11d5ae9ad54d1a4f567eca144102cd7252cfce66ea5c67076f5952d77c15c53412a883ed6ba0b2f1ebb8b1126486a28177ddb0a75828e758d06a9c96dc1d47550b76c20308eb39,
  0x26fc2320e762baae2bfcf2d2aabe45306564311b645f1c7cccbdad3cd707dd2cc6ffbb4a45b95d2d9b9d1ffdb0a94b0ddc4463fbb8ebbcb71346da0746ff4755159ce818bae63c705a637301df55adfdbc66987a43ba18,
  0xb7429d05b77477b5e4cee938585f5ab2d643923b6ced154cafed083de5c886ea94117a834246ff2a2ec342fe6c5cde9d120170dd672ec7b659c4caaa5ffda83707cdfc94eae5e5dbeb75d4aca75b0a9c85d37b7c4efec7f807,
  0xc5c1fe0b7663566fded3ad34e131059b45440674a7c437f601fa60fce4de187f18f03896fbad9fda717139ce3ab52d6d41aae9be76d0b8a28c254b47288c2e1347f0056c07463a4780ea128af6585eafb0211ec4f9e2593c8594588e43f9e834adcb24f61f9bfab890404727404fe19,
  0x30abb0d0cb8365d42ac29e380ea66a5c4f8a84c6b4a7931d5f5633684345e58737afac0a94b8ae6101ff29068bca5ae6f06ad9d5553edcac2ac4278b1f57d78f621a3c071c6d422cd296a091d1afa605a6bdb7735389b27eab113b9fec670f82c78537d9251c069ed246595d18a4c599d3834a2eb4ba39862564bd8e5ba0829ac0a3cce81b1a2aee3e293333c8405338f8de7e517cbcaf0ea094c8447e8a6f3ef2efdf67125d8c0b03,
  0x2047731297ddc9319daafacd74011af9d7825424bfa7eb5dcaad64dbf3c35b815709bd26d17630cb3d1b3368ad2ba4885b158490f2bb18c4446b19e8103bf94807f5e324cbfc35fb33a8e98f3d3cf7e13a9b03918d38d84c13f77da73c11bb8adc23baee970ab35d570ab6e2b81a882df8c30ecd257825300edd7ba41c3b1c3142123f61d509808e04728e49b2b03cc33b301c39b65f81b0,
  0x6139f111fc5254600308001433f84f2c7713eaa8b4c1021b5bfa86bdb6bb291a693ca28821ea329cd2529fdb078e508e824a20667f682cf4592471f37735f5c05d2524a8896196dd21044d05c397b628b40ccf6454ee9dd42ab7c34a15e8309e1ea2bf709b4a7940fc607f9522df694d47cf2885584d822caeacef14d43fabbf57a32d1b8c4a67a8690463806901ffce916b28aa0d4a83e949f168171303072e1051d205bdae06d1e6be5a1d,
  0x4345aeca6da1881a88b25df73186bb7e57ca35b26944f3269145ad72d238bb64f1953ef71d2e5d105ef2c730d545f14c6393bbc7abbdb46994453054ecd890be6ce68ee507ed0ce08fb95c06562b0ba2a1e652,
  0x17211d8c0dc68252aa8908cc3fcb12fdf086413253dd8c40c1fa76404383414b9c3cdc41cc77dbb6682080d5282975425b95b7bc811063307282784b98741bb3ac6d1089f8e4a3a49ef46010afd8a529f4a4fb1e7e3e5d0da789bc1feb3e3b75d8f97a63c3795b52d1d4686a95cb2f7587c878265fbe581e4d5084b9d951d3d359bc9d191eb4c863a8eab10c4fcc170606249110ecb7a29c,
  0x30a7a8895020f165ba3cf8fac815ea7024c81b93b669695f31cbe73b83c0858a137ecbb220eb3675b8733b105f681f03682759a2b65ee2d99632259d34fd9241fd76810ddcc5f39480dc05edbd3499d6f5f,
  0x140d0bca33001c8e5560d4b264b5d36b308b9f41d4db3a73f48265dbd8f9fc6033666cc32db5b0d2ea8baaf74709bfeb9f0b8dce384599c527b38fd9aeb911dd09f398c0a0b4139fe23e0d84ed17651c95a990d5a3c1f7b67f672c1b604c0320ecff6a72abf24a97b053552931556e19e715bc79ad0e9abc2111800c3d932b2d29dda84be4738269509da8b8f8ec06bcc0e6cb8d63cb49077ed71a0c2261992bcd2f4411c86ed4d08f661f9168ad07eb36ba2,
  0x10e8916493adea5b43f405db0114157dff7ce6be7d10c39be17cd45f55bccefcb9c8a1d3b886b40a47ce73089c7722be5adb37554d48736b7dfd259d90a37c3122e21b012eff78685f2c7ad5e0773b5672f9965361f7f850146d138673301cf54f0d7bd01ee274198950474eee4f1c3e29277d38b296fd74cee17f2659e5070d7ceced02b2ffa38d335465,
  0x4662cb3ae5ef6e6b04f49ce79edf1bcd493f7caa9061315ce26001f4934ca7c5ffedfa091eb9be4af334efa74ef53483194e45dac1fe56c7a715d7942b8741cb8f3847aec39a575baea844291ad46dea2175df0a014c587d9b20262caba8b7688fc02639c57ab4b7776fa681249a67aa6b2d41aeba64acc40eb0fd710a1d226506999084b22c97b07d1504c75334e77d614942ba6252d16b193d5bff95ca40badf92ede2ca4feeb7197ae726e8242a7ce9c9529ea41e246e97b7ce84ba928ac40e12d569bd379a3d203af6973e6b,
  0x170814fde3373c54d6758cb985436f9e78a4f082668522f79b0a0885e4dddc71c81bc7c5aca1255e0bd1ab4c02780573a1b72603f213629f38acec05a70271e767b407f51262b9f001dd45f9cd1f547f794f33761577d8d8f3eb239ef0e1dd8835ff422fe0077238b8ef5afb89a4914a2a87780a311bdecd13d4a02bdab744c47a26e5789dc1fa2562a12444854f08718c94e618b360918b760c4d9243de4919809f4bf9ef694b990ab03248a03ddf45a7c2a5ff6286c244e391bf2ed3956e5f8603992b26e4d1a31ea0bf496b3,
  0x883b460784b6095115be95b900c2a9fbfa40ed09b88aa739486e87c084c1dd71185567eea28c5f1b992c907b0b97d5e6172e534277e6542142f3057f35a64796a49547ad2c4d94d657ca67180a000abc1511fbb48afc696f107a91eab63e5bd79cebbffbbcb44e66cfec1b03d69ad97585b7e72e6f611275ceb6385f14f1160acb40608de288d191d169add615fbe89850bccb769b72cc74e6850c824dd6617d16d40afada,
  0x1f3aedd36485b0c262d2aa74c652b83accda834b66f200196d7f4a6034e7f5a4702eb51fdf5dbc0bd98d2a95a81569c785274c002305ffd62ff6e917bf51bd3481b729751c3425b93227687db6e83f2657151bea84c7bd9d4d236ee4e5ea3193d7dd98348e24c3a82bde4bcdad8f0a,
  0x217e73a842b9e7a7728235cdb91dddd49eb7e1945ba0d6382de39a5a65aeffd5e8d39ec2bb194811541ff9e5a864e299a97739a49e8cefb46bfd0b02c355fa19b2569ed59d1203276190ace4dfce2dc154400c0a58afbe9da3dc6b580defa203050838897c7294e0f2964364fa002c9de2e8df851c849d283559b50d8afc3a9ebece6b54333506eceff7aa0163ebcf2b34fd0c9530,
  0x25c90245f6e98fe8025cd07cdbc3e1341ddf96f73a228f5d6cdd8c5b0f44c22c3a8c03a269609d4f29b69e25146ea62c2cd6feba1d3cfc93b096540112c423302a614231e32b2bf815d3cb20a4d9bf3647843f4c7b33eae2a4f991c48794be134b7bb2a18ab6b3030c89daee6b0cb7ae40a48ea3cc97d72b47cb6ac7b565b72ec55b371a0a844b34ad7ff7669613f6f0f7ea15214491e6fbfaf11d,
  0xc2b302140f56fefcc5a3a19e1029997629951b615dbe3e883ec9671392ac653a4af5885a341a4b5de6cc7aafdefba3ac9fb92308b4d3bd53ee227afddb7e46cc306b5b064c06bb074ce5e34027b2b5ea96d50dd1fc970bc7d1613682906773f0a5d84ce582ef4d1bd6aa9faf56adcb6c3459d4db5e7a410060874daf7ae1369d32889e47db6c9950b8a7a95029019a4a,
  0x1523e99d880fdcfad390868ddfbc58951e3fc853398b3bb7faaa1804c81e899d49050e0e83fb0d49186f7fbba0e40012fb810514be96ba1524fa6864f5c118fd5c4c675e8a6204ae127151d6d8ded9a80270785567c134879dde8bc2e782449d65b774c5080c69fb1582e12c6df0724b1b177d140316fdce1af2bc0d61f1347923e05c47bdc72bd48b4270975ef3177e91efe965aca9b6cd6d73d,
  0x1ff7fcc61bda6b338e9ab56d993cea6eec921891082922c8126a835cf5be1fcec40d39c4b24bf51e3ad59c0970596033127f2d345d4d6c1d722adfc0f7b3f51cbd84e862a617b6bb424de212dfeb7228c9dccb1bea275fda1ee4f4f8aec4bf784c6818cfc9ba2bb1e6cf25aa768802de377ce9bc9a0d95d0b14a732a870f6331ee2c1f6c84b320e6fc0a3ade87e38ff54f46f6e29de36f24108bcca08d1bcc106b22fce0f1acbabdcf7d6734a67b21ed491cbc1ab08b05,
  0x24a9c0e3342660b98dc5a114beba734e959961f3ae0641adde88b596e4328172ea45f16ea56aa0c4471d60a915003f5bfae7e1f2457424482a92443416bb0fb7ca5cda3b98e771cb41ac50226855062fe0a1a73dbc9d70d897fd023503a26c37799700f273ae95e61246106e74792e4b5866fa11907991cfaf,
  0x24fae41808a97ded0a6e1cc46f484d5967f0c0560b2a3c9ed79653b903e2bdb7dcb107e9bad8bdee50bcfe3339ac47f4f7a1b43a5f39ef218f7c815e6c76973de3c44bf710731b42b82bf3627769bc0bc3d118dbc5c9fcb9828f18bb7b67f5ff78e401f3d76e84807b4d6581b47a36ac214f129a5111fbd265b76c63483e7b30aaf0e48c09df67d211e1abd05a9bca48eccec9d0798faa8fe5f559ef4836f3e5716dab2e53fc645a301b89aab388792cd735cef2f5936d66c2217874f4,
  0xf8a0f1be3d2f992bd4dbcd7dc0ae0b71b0010386437eef1fd26bd9e1c81d1d443ced97734f17d0d450f2abdb0e781384a340dbb367f65cd722fb83b722fcacf8e6c53ce8ba4c8ed5c6ed14b38865281786ee90bd2ce2e90b8a3e5f3f3b9cd9c5fc4030f8d0d470491f7159b72d957c9e7b3636272040fb89f061fe9dc03881c4c0ed943906d15cc76d27992450f3daf8ecd06840ecdbc6ef1b83eb1bd94227e906ef6,
  0x3343e4df7cc845db47d418412802a1e3930ec2f6359f14ccf18a5233376ea81ae16b3127862076bc31f4aab280a03bfd370fdd463510f95e398ee492dd17f6d1978f32853953ca980b9ca86d7d739b5858fb3d71805ca577888b4326b103fc798583ae978902115b9cc644f518c6afc5994a8c416d8494f2c3358f1f0d047760196f792f266e26231179d068f168b20a7f7d40809b77a12c53265032e7a6edf7000569a,
  0x12ad1cbd85034a83aca62941d5c4a1e065d28391f7a90ab51b35ca9e81737f0103fc0cf183ccd65f7a0f6a705eba4fbc970834c5cd8a79387e82e4d776ac82403c6fdaa7ac0d9ad8e801279aa83fa88167d443c0d3c2c1e0a7b8ca37aca7298c1cd8e7b241ae9e22905f4a61194da90b87bccc2613d1,
  0x1d0f8b63e9b4f05fbd3c55a31a9f2d8b113564f114a034f822ca2d1c183c1dd80b862537466f7d72abc648c81c881a9f0e30fcfeaab13e4a3d7ab8cf120482e61d21234e989431f18d55242ca3df1e47a32d8b8f2f488bdf1572209c8be91c474d14b0f3fd82ce63a03c49412cd6bb,
  0x311031014508a6f49e89563c5c43e7c3d7abc38a821625d4e1082bba29a93d6d73614df00f8f3255d674e3b3d439ed74ca59aa2f2fbb4f9af7314af80f41e38a825d658ca184e317d48ae1ea9cc686f6e0d00e2f8fee9793b6aa360ec5a9f1eb76837d96a3eb583aa998e26ea5fade25b9530fa5a8d716130189e6d763899ca2bc1115d4b674e1e6986e2fec73d9e00871c435d9c3e251e973a0a08c92f872ead705,
  0x389c78c3b7e46a504f2db1353ab538171493c3dffbb4848b0e27fe85b9e885ecd1930f95493db7bc1163ac0336ca9b62abee39f09edb784c4b3f6064765d3d8854e520161013b0eb8646509e3cdb081dd18698757ae38c14b630a1090ac8502889d6d4bf0bd9dd46ac3ab30f8f7fc6cb1ea79674bf701e7d56bd7bc1b0c88ddb5ef4d712695ccbcf4acc7ee717fb381cf76fa37ce0e67e43bad36aee15f29de652,
  0x2f15c699fe5c8c898fba0beba428073ebe36036cc7ac688adbdb4de372194afffc1a871477d209537397c3250b4f5fe0c6cf9af133390eb45555847c71a9f4ef7d322785834a0fd526cde7089852b8f6fbcda8aeca0d9419430956906ba47486332e8f54a801656ec34a0a08cd0b714b716fa1bd124a17cc358d4fb9af9525196671f7e229e9b84165873f9e401c85ea0a11d867eef,
  0x3004efffdf67f7eec83387f569fc0b6aabfd43ac8746a9003d5b474f5de1f39c1b9c3676eda899900d11d672748b00e07712a0f3e0fc1ffad95f75576d590e4fb7ff66dd758489a2ffac0af1e142389aa5994a795fdd9a9fb90e3d8c14e3c78132734b00dcb2db4ebc2c207a35b1b74921fe826efd1c8b3112d20f6886b7d988ce8,
  0x30378588fcc1b95d1d4e64704c0a0134889986348dc5a01497523d481e728f2ad5f3b27c4b2efa4d3b2986086ebc2351830fbceb30568fdced93bac685b2109c0e6f37a9ed25a1ab1ad5c74d333e6198a4d0afa5054142d88e5bb99122cd117a77f74d399896e2624e89391947ea96f2870f8fef58b633f62a26ed7009e3ff33c73c21f590109d06cbc9b54e4683b7227e84afde2389e61cbb673168a1be98790df35fa50a00,
  0xe50423e2db92b0ddd1b1ac93d9cc2f42405d1812fe93986c489ccbc0be17b21facfd3ba6252e88fda186ff76d6cf313714e3d38c96ae1fb403ec53f0dbc19e9850e79251885e0db9d4c52b5786c787b9d471209570f37925dd20cd70b78ede566974c0e1dd54e21dc1cf1888d242cac208216a07af420b3d57a71f8290ae1e1b7e489c7fbdac,
  0x35c64917361f1149c23a1b8be54aae7eac6c4ebdc17d08d856efba1363abaafea2a70ac8505510f7e71e9ae67cc1a21ea4bdf79504e3825d6ed9b50c5fe8e1463208dc5f71c828520a6fddc96f06fe71c5e9c69853f28da89f3c644cf31924fd656b06a23b2fd050c015b6bc1f3d7754f44aaa8755e799032f1467ed63e632d779623a3f6f4303663ddf54615bf00b2191c42b3da67b0d166d2872a716e8f3c18361dfc,
  0xc14e21306f6a3d160eb72f115cba8938f7197c7b6be812d353d52eb0d68adc5329644926d9999557f05ac2b97cd63f9378c2c51097f1029bc7e8b5cff5c55040824d6bdd6189dd36db8f2039e898edeee3957241f5820b5914e0f8ef38a5e2ea085ec8ae5eaea47151f82af9521b80e72d0c8c626f3ef8776a57e7c423499ffbaac1ada50f8ce5125b6fbb98efc70f9cd8c420e29bad,
  0x12f9d05372be48209e8d28c839f715e7decd161f9834089518994df4a53c12dc3d1473e197488230b6d1ba8012ee46aec35216f871b5a9257471ab1a40f66da58a38910e9bb7196fd64c2e5e19408b2e234f00084adf5be017bd67a06f4ca9f0caf886c3f4115f82ed3f0a1299407e3fa429fe27db466bf3f31cb41d4d49d9062d07b042,
  0x23ab4639b973d3de0082fd0ef832c2fff8f6ac52679d2c358e4064fc38ccc69cc6c47516ec5dab8eaaeb14318dcc56860fc45b010ff6dfce43e857553f8647effe248d624b2b2c9983d52b97cd78f727b9595aa9f0b0708b1f2d8932775a6842a1e9bec99a8ceeaf85116115a050478f5a12ee1af0bba5fb1b5969389c4cc5055405e29d39d368ee540bc58b28d21e35b2248001daafd6e4b28c9bf2d4221bd3eaa2,
  0x65c560aaa95f2dd54d807def67cbe0ca6339d6cbad166d1b5b3e705bc902d0fa08fd6ca61a880592c0a402215020877c890b1a8d60ca7b87c9b9a17f8677dec4d0002c86f08e1a6c320215f5a19a2cb31a42ebff14f9fed700867d8c0eeeaa280936bf8edacc6c4e21c78da0470609195c875b19d3fd901f53008170d5d2c65b9ab7ca77d457b09,
  0x4ce534a115e06e18c84e5edbda4cc08180d27530a36c8180ff4930d2cde77830e5055fa242190755ad84cc254b76763a18dd66283c1e2bc70640a2,
  0x5a6e4df7c2711144dddf7dc93c07047ecb4f10d5be83b1e4610aa1a3fff2fd8aa6bc2157e10bb167a74b70d2e277159cf7aadb8e84c92e1c9a92ac49b8bfaaf5a9d9f6d58a259495b7e8035a79811450f9c04976944daff589e82e3789b236c5d257dd56408d8bec688afb5bda2cbac3c6d04a1,
  0x27f1bb2cf19d5bb3dccbc2dccbce8e0a510d87ad89e172ae9535b75c12a3d94db13f569c2a67573ed4f1d6c977e5636031505b058039d0b0ac391c2ae48bd2c447961fdaee93d91b8241f61aa60a19f03e8991e039746aed8ccaf7c1d5fc,
  0x2c351b3af3a3b036f06bf601aeadada09db4be62122f6cacb1757428ec96fbf276aade11d7e54aacc2c31d02929f3a6e77c83d91528f54bd20d7fcdf4a6135ac28babc20911d664b67e3befc5d5da4a6bcce6596d8ef682eb5bdbed35c1c41ce926f745b12e27d4a6f46bcfd35b76ca7aa602b65dd71c2362a2c87ccb27acd4a3e7a49fc9bd6f3794298fc490195dfece6,
  0x127cbea86c9530fba1f75499d26ecb55c9241b2a4bdb4d208272d7fa95bf09e7e8f41502209f9e623ba754edebf451fbd850ddaecc162ab6ebd8b11d81dbdcd6d9ece79dd7fa78d90f7366b7a0388287272085d110f09a9484bc8e60fbd3ff5b193b7e93d9fa422148be2ba37cabe5603f08c27656207708b216f184f6f5756995a134d54a36c6d346c73b,
  0x288b546e9e0916fd1b98fba2f1db53d7f3232a3c64d772ace977903f39754f93cbbe1460dffac76a00d97c600a4f9d26c926f2d83de6b8e312a7b7d485be875d89586867a5993ec8ed356b30ab08a,
  0x1ea04c55e3961abc871893d07ec08063f1d44cd84532d2eef71cc62edaa7054f02db3bf88ae7ac49191b9e5603df3c603fef0d44f44293ce30aecca4f59bf34f959ceed1c8c8d958544c052acd16077c512f29b65d6ba68d479c6de4bb355e67185aebe4ace6c0d8c64b8c22c9131eff416b9af5bc1cee921f1f032c0fde42981bfeb181af09757ec7e600dc6cbe5ddb4a64db95ddd2c2e351fab8fd4ca5b2b046c0235827365aa67305278629602754,
  0x10943a3b7ada656b66a691de1640faa234d7b13ea8ed9954cab59547d8b89819be54232ef970a3e694147afe7bbee53184b26e237b8d88e94c517e5a97ab999a7e468629bc65000c1fa4fba9b32c1c31cffcafc88d9ffc87b08b9f9434dee6b283e35c39d4cfd9c7b0b867755d7486982476e122ad0ac887bd7ad189b6aedce6974220f0cee31cf0a04012dad54b672452abd3f62156da6ccfa0a0a924202bfe431735f3952a975b3277c27332eb9cafbcbe20ace4251a292ea367b712a2657e69,
  0x8033e3e3695897387fd70e86fec43d40310312462f0742db9c7d2b9b66bc1445f87591b6e3a8025538eb9b36b17267d48d33af001a9310ebe99d05fa8e3e9050de680d906bfca1e23abe2a1afa00844ae422b28ad323ded33646a6d911e2d7d5fe9f69ac86afa4e4788819e46dbe43fe9e98c84b52be6214f17186704aad4ce2daae1b1056a74c7ce3151c530456ef92e5068106db4e46318685f6b82830ab579784f81bae,
  0x1445e49f20762266ec48e801ca44f19adb0cd8f8db4b82999c00eca131283732c5db4abf8df9ccabe74ed3d99cc1a31bef948a663e50ebd25ef046f9034aee8b807d74b48b559557207a3b15f10ea5dacca044ec5d273b5ff1816acca708406dfb1bfa10bca81a6ab3f4721986e53f5fdcec12d31f2968008c55d5c2a28fb6e571f72d7a110c51a3a84aec5bfb6597553259eee39297dbb67052341160e73f370e7ba5263,
  0x65a61a443a41f0980584c8d97194ae050cdcad0c674ca3b4153f081719c16a0cc71714542843e76cb7e5d1daa7362613deaf74da84e77ffcb9158daf7daf1beb6ab57bc7bb89db0457257bd90af653167de41a05e3889d1f6951f0faa9b9615355aadb63cc94dea1f7aaa8f5cc9a71b3659ba570abaa6405929c325eb58deedc56ca5f3281347deae2d3ba185f984722b6aa5c48cbbdac7f430,
  0x1546db85266493d0da8c17349559c46fb3ab8da47696e49bb66d3d8aa00d018244b0e2df996fb53cfd61450105567d6d39f665ac98957af7b9c98c3de8b13e49cd1250acbc1d098c0f9da268dd20749fcfaa433586da095e2d2584845fc19e31cf9b67572b6b961ea6dec6f94195bddebf18d9711473522c11e520caf05c7ed2292e0eee103dc9e7dcd79883313a2ed60259cfa86a42edca0659a208e302625a3bf6317854bb50a40,
  0x65fb898657e3b5e0daabd0d81b76a5dc9b5ec7c0d87d01197ede2ce1a90c7f2e732905449ef21eb1e0e04778e1866db796a783c0b4ee634f1112a69242ae2eb3710bb1949e1439b24f0ab7075e9a8ee8df300fd89662bda0fe46d7c025b03e2a4346f8edee1edefe92ff572b47d652634bd906c6863d02416c2037eca95dbb95aa93da9c58f0c1c7d054abd7bf9382beeb50f,
  0x42852ac12a55815f5cb13efd8e5fdf76f30e670dd42ee415f5dc458df67e6cb89380e05be8d76ad9213fed0a64e620c576c73071f4c792af4435cbe4d33b1a5ff027e2e6396d73ca6c7b693b81daa9e459d1ec8bc3288c3e581eb7defb,
  0xfed5b140e394c2b04c0dc00f4d2f179e53bb43fa49003f114c45cae2fcfc9090a9a46d0225ffedc4d059b357ad50361478dd71d19e9ae6b9b,
  0x1f0be41bcd5c0173a0af72a0ea094bd865fe95f9bf214bd86ee328493d7185898cc7cecaa8350a114d80e5f189ec3401f0074fe6cd60e72a46f6b2e98954d70398fba6f1132ffcf0a82ecff1e19d20db6a523d3ec7c3f529696d8681aab9e72d4de5b7c939c8d50ccc633c5314d1d1cec7aaa385d0fe69070c7e6af,
  0x21af01690f4e872d243a6a0b5ac2928e0181b789ca4f4282fa8e042e9e29948b5b9a01181f29e431ccd2ef2d617c57452e0fbfc379cd869160085ae76f6ef19de50f423dec8813c0984d8c8e26d88f6f4c6bf706a010af58cee337b28472895,
  0xb722bd296c18e8f0a51e64ddba8756e784c0dfef8ba15be56b61c7f86fc4d7bb90f4dcf081fe0121f3cb682957a19bf8c01af90ff3e9b7f5d753efbfb64ad07bb8d2d3394e836191fc3e03feae29f414df1810cfb5596fb957c83a0b5e5241d4,
  0x15cb76b1a259bd7053ab16a44cf38a682eabcf0ad4dc6eb6d84cb67e15c263ce699359e69376eaf46e719b05d54a18fe930770167e3897767043bfe7331befd85e889b9432a4c73f1785a36fb9e3615a48bc5c30b117794233b39cffc60472fdba8e8bc2c7ef03c946eda5547d25011c2308715065a39e5d2c51053f1f0eb7666874535f8c74ffe93dc0c37a0e45bafb574a20258802543288047487c606a1b8213f783573ac24675ae67344cd75effd92,
  0x1d6a4022d133d76eb64fa52380a4f90e92dca557bb787a8252cd63f06b6c19406f3c1b02dfa05082ca13db074f104a243b14e8abaf3b67d548a9a036c5c5ea6bf22bc1a43e101574f0ccc3d0ba5e499db8fc589b94dce0524569e6ef9893cd5375583338a02e0d693f9c0bf8c0e235e99fc612a2d2ca431e831d46ed3fbd345d8f0d5ce3538d4e1e6fb6ffa904ce5cd2616cd73cd7ba77339aef30cad8d,
  0xed7c343380c198a6a3b7627314f226e8508ec224ce4979c83ac292d276b976818b9a3efb2858b744aedda3d1a9c2073a0fa50d03541ff37aba6b7ee85bd6bf94752fc794fad33b70ec26a523a06590a3b8e35728e9645207a8ff40770534fd18054ab8c38cd9430d7097b618ab2a7d2b9d3ed3a072fb107067faffbe9094c1ca22be1f56c7739f28ad15d5a732441c9dcecc42af67d89e0d507ee26fb374ac6a0e120361bcefe973f2208b2fa5db0e2edc882a683c7344b87e384,
  0xbfdf81db7b5cddfb8aea51cca122c0c2ea95cde42998a26ecf060be2a62b1e3a24da69bacdff4d46fb2a4f40f44bed5e106d4efd682788bc5c2bf40bec9eca2a2dea47ef567cab708ff04888deeba6c2f1ff425b4ca81d111846412e5d6b48d39c71174ea1f5d9b6293820ea4af8f4704a8a1a22b8ae3b095bb64e23675df38b6ae0ef53baa9fb9d5d1838336a66ef4c3292db7863cfcd27ea2ce313e8c6a7c558c5f6b28dc8048152c,
  0x37ca96e13a00aa0bc4a2223e92fd9388b4dbf9718df90929d42f9c59362b521286c19c480a30c8dbd00fd9c6885e65db75116ef920037cc1468b0ce93fb2defe29d5c6e0ba97fd40b1a8c1cbed77b25da30ecaffb10918c6862f0a4950a28f59ddc7e85de366c00b745ce7d8fa2a0d15ab3a96af1a5ce993e1a91b8e5574d03ead6d18f7cd742d2ef810204607867efe8481cc61fa360b3f7a0d2a048d0086,
  0x1f20d051bc3ed1c330c6e9fe2d0a7deba3bcce7a52c15eb58f5f8a236262d0ed04a3a6292debdc49aff04a2ee17050f190583cff6209805ddbee179fabc4228a244d98dfbf75fec733430425732c29d1ada98df3255007913e5490e5936f260854ca7cf5a8fad9f438f8192698e5b4bbdafcefc7a15b261f56e1672fda6741ac937f2542e4720af62fd70c20dd45d509876a594efa48f4de569a32d626d361cab1e,
  0xa14d9acca9b8c256d62876eedb168df9ad638b72aae4815f0d31143a896ece7ba6cc3d9c227a108c45b1aa60eb9c6930dfbea05b6e28ea9a4487ebb561647c33681e289e720d37a942b8c5e0107e923ff99ee9ef20264223b8694f2c6c6675329acf9aefedac6ddcf53458d1cc05d3847114bbe3f84ff3bf72bc73253344c33c138b0ca0eddb31ca5310812984ad8656cc452564c754e1a402e30406d683,
  0x51ad647f85939ffaee5662d611f3f1081a071e6d77def04ee94bf4c9894b06cd48642f6e558e51f371d536843599e3aebe3c2dc18f4170c03922d9e71007bd8e60d92c4f16a19aac80d8bd7eaac157893c604542dc1806b1520fb52460533d8527851025c126f5e86c7a9f4c831a7f56427886b01ff50acc61cad74a5c86b4dbc9bd6dee5,
  0x697b9df80f05ab0cd4f2c08782f80fa59712d36299031e1ff53311b4491973f8d5798a739a4959e710bf6c727ce147e4f135ffcce60b94d99acdeda05f7f83b887676b3adcdb704fd09fe55b0b8253e503eff26cc69ba981ed94fa309e9be512162f0769a10c020508714f9c722d706f026f6ec6ee3381ad20b16f1eabe,
  0x6657de210706e9952b2678008a52936af5f673076a4872edb8fdb1ef3515c66d2b5b075ad3365d028b83621b98fda3e5f9edd312d5cac295dd49ea501b54c66bd50f6d59bcced80e59fb648b1eda4eb9271dd3eb410507036b273f4ce53452248f9eaa6ce166e7729e1f8a5f9ae470e941c101abcc235ce1cc8a792e9f8,
  0x87a111608474f01dba6778345023fcfd7d0d609c81153e2d22302085ade8696379a54ed27744662febb9908e985da7aeaa5b8923692d2a9df2d2c7b868405f793dccc88ee35090bbfcd5686a0ea2fa8f1b58a009dc31feab03693691661a4ea9ce962f0e4e429136d2410599982a114860633f1f122b781ea5ba3ac74d4b74cdc2accd47c98770c0fcbff6920847c,
  0xe9b89c0b077f7099371d8fafc6a9ca23d55507a658aafd270ed40831c7ef3fc5741323c5730653720567eeda18073723447a94222ef17b28079f8da0ea27d150cbbc15f4757ba7324cfff31ce421b04b4628646497c6388a592cec211dd08d778f8613c904629a0ee042371c4863d1784617b4558181b0e24d55bf542fef5e9489188d6262273c85dbd6e598b9679236fe3e4548fcf260d14,
  0x4df9992a0576bd5fc001b4c345033d52d55c7eb06c0365176650e5003e64c44ed1bc3886096cdede352dc84051d2b9cc0b58a8619f8b8b3945c4010a1c308e078c9146407974b0176f3e4f21,
  0x13b12699c088ac38659ca14b3669c40fc8b2931addf8e8a7b18eb56c57bc2f7beeee716618d004973d4bf74f8ee768a91282d417048d6b3ed03118333b34d939661f6c4d43263fc146d99486893e43bc32e44f6a1aa556ece405e7b3157d029409f892213249013c3ff561d8124fd714ffa8004195cee0564ddfca0fbb6a4632b140e06141a486945c55c8167d26c7a5877f2c3b21803583862c04b5f7d44567a678d574e7dfcbfb8b52ebd8682428ba1cb2a,
  0x2603126a752b738b451f2b965ffdd85f9aa73a5dd27e0c223a214bb558e2fb5ceb8b4d816c1050c13b87b73f05fc9945c2fe627d59cf918349baa632847bfc10a497e9bddf20a577d2f23bacb76457606ad9313015e42858c35cb837d659f8d2e7d67e100f67f818209b7c05cc6401625c295a91b0e7,
  0x17a9a2f1a2b912d1653de7e051518e17f73cecc84ff05b3576e90ecec4e764342f653ae2e8b4929e2ce5de27f09fca1f7a18293754e2e,
  0x2e867eaac0ad183280ac26de0ece48b31d56ed0a1841f1078dca5f7f390c596144544f80a9953fadb6da30e8032af1a0aa488729c15ac4726427a1211873ad0329052ea9e483b1e8cdbb4e28833d07f4c5600b1032733b029da003d50d959621cf3ee7186386e6896ee54543a6dbd60591ef,
  0xc31be4dd48d265088ac0a5978cdafa0edbfbbbcbddc5adccefdfa807ec514b4a0ce161ab3e3ed785edaa30d136e1fbc175e0290dfd31cbc6fa3d1b490ca51090631e26b6a9cce066edb7ca410feb8722530337da4ab86a00ec994c9cd5,
  0x4dfa80084ce25fba04bbfc713a07c4d849ec4527fcae4fac10368abf917a6be42106638d8f8f13c1cee732acfe5b9de6717242bcb3d52c92d8af3671c152a6004a2056b554168c85f4fcde567c062ef3f86ac7991ceb51951c7be8246e2c8f519cd872bca3ca40802f300652fc8000acc1c6dbcb7f016333c7,
  0x84bfdf75450b8d8573b27c3dc7af24b3ee4ac2ae77ae9981366115bfd6fbba80076e1acc5165083713978c06aa711af6730654675fd7573a81671558e6334f7fa5b25a7efce3ac215466b6443beb4a00f48af34623b4c9ee3847f47af7b954301850aed576e0ddb673f093c6756da00882d1f9d6caf41cb6d818d9660206c0079bdc9b,
  0x73d7d093806ad31020baedfd18e8093c44fd551797ee0480f976a8c99d8965b34d7bdea312bfb60275c63f404ec61c481a7676e998e36075c510a42eac3e80668b363b4ded7b036ed5ad730c2fb013fea61bb8a0d737e31edc9997e0d0,
  0xc2a0b99e6da13ed525b6e610117481e51d5b4baeb9139f28a3712648559ccc52db9d75b2b7454b8a984bef7a97099aebba0c1073a73bbe6cf19acbbf7310c11790,
  0x1652ee1eb182f0e1d8d6fc9b36828a1305afc60cf6dfbf6b25ef281b06674e5d701f2b8d33b381dd92ff56f1c1336072ca63d4258c0bbbf1d05a160ee524c525818dcc9b818e9bf5a9640bfa5df643d597d25cc0dac966ac41e105042e435e8436fabc66ccf296b20cdeb00f260039643e8df965a3a84d27dffa86614dee3cea34,
  0x841ab46947149a3a4ae6b7fe508495955d4b5b2ac1cf4590e2b7dfaf41aea598593499b280cf613245c39795df028b92daff302fc2f915a63646f76839110cba9c0ddfd,
  0x12daf9846c429880bbd8696815d425221fe30542ddc2dbe647aecf65bae28b5a6a73f573362207854eb601f670b1207101b047aa682e24de615012de8c09cc374810a1ed506d6b67e990a47f91ea4cd632500b2ec1106243aa3b283b2533ec14860468ea43665ec5f39ca07c592e72b3f6dc588f5ebdfefe740106102c571,
  0x746a728b6a73cd9773fe86d266c7657082ecf452449e95c4e7cce47c49e47ff45a88611d0af4558c1768f922855f3e01d080a7f5125b6620fb82e3fb4a6ae1e4d4f0ad6933f27a0cf03960896836f3c8bb54eca03d067a8d6f617ce549fd5968c9bf242213d5f8f6c6aa9296bc06a7517415e2a16d2ab1570889c,
  0x4f22914d7dca163f7029a643096dac13ab31c616dab13d80c610d9f6e932165016db68adf60cc4daaf0d6d97cb17b8e5db87572ecf5d5d3e5eed926e6b3d81cf9cf5117bb18d4b102cd87af88d6aa939b56e035652fe3d7da77184cba70d0264b740ec43421e5301f18c0002cb90728a363a90c03c5b9a5f0361dca9c8d887636b2d0c98cc0159092b1cabbd7e215c1003f87bfee7b1bf2caff2e158f97d672a534aacdf1187462,
  0x3f7c60c64a94168c88a89a2310cb367c9510dddbb931eff50ceea3f94a471684b2f48cedc76bc93e55780ff05e4d615389ece94e2536fb6777c106f682c0bf13f4f2bfab330fe5b74e15a1a63163a80d58638753c32c572f2a63be14195167ffd0dddbaa75d6ada2f850f7a4234f3066b5562a826ea395e65e0349e14d443b31a4c6b1fb55e13462c8b47b2d08fc05d16b232e1140fc3f26328b25d200e2b3471f21d72e1bd5b02cb7608,
  0x508ed255db424b93187e95f3cd08ba9c6656e776e6d00aa51b025bd6ebeb01ddf288cc0d27435ccbff9d0c83934416c8971229b68993d4a1b6845937d0ea2cb52f3b549defe735eadd1cefd8,
  0x605e02dff1989eb8b556221a3a474794dd0e8f5946dd4bd2fdd94fd03ca949f388984c4cbe74e85e01fa38889d0ab3f7ed42735c82d72410131cbc594371da44a4cdcdfa17cfb194f77b4a8cf496b9313ec64913531f1d6df73e7c87267f912a81fb026760643ed60679f6a13b9d127b254386ff95d10392e83bf57b1beeffccfd01c81708371111ae3c20c32dbbd047974d9f4e91bc1816714db9,
  0x390eebe59637ac6328498743de3e36b8c0e757ba793d06f9ea5d801c40d37d869c91bd762039830f64bf07fd787434b2033cc70a1f01e3dcf1929af3be6f8f0867e6babc43e4816105b75ad1d882ff3340b61b22dce952b96c73f9e39585755155ba3c811c63629b5670786caf791a7ed585aefbc,
  0xf38f6e28036799b0f02e5edf03872a90423350dff8287be429e906db0f9b1c60a5bca1db37626096118ddf472b9c29beda339e908479976f45b49fa2932c413c9c5ecf8b5879b82bae84307b864a94eb0572953ab844ce4bcf8d595c492cc4135e6fa28bac05ab672ebf86158402bf5ba59375f3716dda05d63959607c737059204602472eae53ee5bb0d7905162a27893583b307e25bdd2af0a,
  0x73aa71df3876541645a40cd466eac1d92be8d965c741e64f099fd727925956bf081a0fad1b2a24489b339a060c9675ba2e1ab7e7eea416841c4e866c73fc12420200deec3e1e6cbcf067dd148aa3b701b7b079bfc6f3e45945f62f753158d288cc2b905547b17cad807c53b3f6106d411edaca373f0c8b104189519cc48c12fb90858c8bd9bcd7461e1944ec5ad23e1399f5f9e38dd109f672b6ef6e080f293adfec940369bec1b836d8157aa52b60d14c676271ae7ab15b37fb823e84919,
  0x144c4b16b058a36fb1e297c4bd343a4f6b0daeed40fc4646d6f8111275eed41b91645e3cb731c410b42a10c1cd2da753029bb8b0b8088964d5c0eaaf410a366052d3c063b7ef0298f0063447141cae99fd09f83fffa5b2b068991ce4857e,
  0x288738f311e31d4a9a50302df119e638a94612cfca3cb0d5edb718211eea2500f5ce61b97f5b1ee86794a805ed8faf40181605adc48235f120a54f33f60ea98850258204704bc3261615c108f62025931d19fc0594ef45e8a61d7ce3ea7f7c62196ee85d19b20305c76a3450bd4d7d53dde8de69c9d8c651f1cc9f9b22056677b6888fb94036287347456a822fae32101304e099094957caa5dd6fcb95fa3636d680f9d584bbdca4619813825fa6cd42be8b06985,
  0xcf6902657986f72754979cba6dd1faaa5e3dbd3843f4dafca6f5c5dc21c3c1969baf160ec5930c1e60e1f9192c33f7bdfe19872a9430da51cdadabe2cb2cafd6b6dda0a737d80d42ca1b08f83c83cf508a3f060a0defec5c14a51485fe6926141aee90a7e7db0118f667f92c231f30bd904d90cf74f8abab18dd63e72ca1500030b7bff643308ba06d8b552a2af34d2a6247310fea8fbe5478ae63f99c8039bb6c,
  0xfeab9c471c5f9121c8e628d81de46f283ae85f07436b7b1e7b9c553353aecce4a626b795a3f9c38f70791d6005c3fffda2c9f648cb47ef8784e33c3c94d047845c99d07442b3eb563462840bed32c998906ad5f6eb2204fc5c741c7142c32e3677fab08b1f6f72f3d4e46003a52fe9eeba23463308a3e15140a2a5edf9a41ea642eee5e9d6588925e7c6e3168c8f7142242f4ee3206a4754c018ceed03,
  0x3954281d08e21f0a04437cca3fe2f5a703aa2bfef45c7c08788e9fd7276833d2db1b624e0e3118b6c2d7221651c1581e44b2b2506101e5429c4bcc66aad648131332b63c5e5fd535d473ef603a14dd46319f77263f2b05a2fcaa59e75fd3c6a378a9dd2f8372c2098c7d72d727e47d3cba65ded0dcd2,
  0xa3ccfc9b412f7886e3159ebbbd79c0c176679710891324572aef84368d8c1546c4d648f1cae59add7f929aea8741dfc530fa474c2314a7ff5c7f6a53e49f8ed2a6150c6905c6f08e0e6065a38899ab,
  0x32cf65626c89f3b3b5db21f2bc017214ffaeab524d4b1f73f72f88e3dddebf314ef03a2a002150f2606ceaa81f72964f41627ffdfe429fd435931c1e118158e62036cb3b1be2e9e12111c17661b56315234615a6aa40d9b454d2e38c7e1e687b32c3abaa11adbc31501dee927fe88c,
  0x56d0e8b1735eeb6bfea7d4597f4893683b75ca6be0a3fb6dbf47e0fcdbf3fb7e114caff204b62aa236648a29b6163888f999f9750b549224d4a78485307aa1ba9396180e5ddb3ae541615eb7d76f47e37d46f794447c0ebe5a3ffd47a9250bb0ff7d442c3b549dbcbd2c63eec1181a,
  0x47d5fac5d428def70f67616e9e09af7f4c0c9b7e2df340aeecaddd2f510151e3a2b9c23a504781e24fa6c52a3ed3b463e4f73ef02afd14df904d714fb1ed27d3ed33481fccda8eafc65a0286ffaff5ab959a2faacc2b34e2c0d73ed84b456c2827a579c34ff144a7e7967f0e22246ecb0b93eb712dc5b074cc24f364284f3c2c74a81accdac52ea700da7d80ff04,
  0x30edc24439d930b4ae4446e567ebdcf0a0eb07f2f824790964617e824008ffa5f39a117a95a930dff75ccc0c0c268203e8ebff7f9290ea5f357ca62b10c0e0f72bbfdac940423dbe80dbf129d3f05799f8f33341a172ab85343e3649b6df35287688f746038cecad,
  0x431c5afb414f08e4e5058250929ccea4fa9b7f82e58a2496fa1ad55831de2436b115ff9b63583ac20db9697f7013c9cc780fe1bbafeace585b5077e822e325a3388bd6e1b482300e79fbdecd1ea8f3b09a219533bb0254aff5bacaf68e610d5def8aebc9ef28479f07c74d3208b295490dea9d1ce17c4f71c7b7a2e94b6d53f912348ace9da327539eafb5780a42b003137a3062dae52a7b7aec5fede83387b4465993cfdbc4db01135cef5cf194193ab8e4ebaf8c4224957d15c72,
  0x1c5c67cb6b3b83dbb1307b9fdb2b7366081d7230fcd3de1fcc4e985434a5ef8b1dc6f361a2cec2115a20a920748b8347db4bcced78d39463a8cdeb2e87baff6f8aabfc55d2c3ba705caf3a88770fb2ed62e2a731140c5466adfd3eeca5aba39fa4c11005fd,
  0x14fdf71119f9e5b30b97ea31f3ae11bfdf03865ddabdfa37587adcbb6eb2a21c9de6c04c4ece3a781213d97492aa5a950b74b0b533ea59f16d3f74492af353e490eb55990a9f8238fb447e38d4235e4e9ad89fad97308ed1759adb576598da0822acfdab11e80783722401998b3aa28508bfb53c0a2c,
  0x38fa90d78c1d373952a89e26704b2c9930400ee566f330c29207fded5c0407b06b5629516d415c6a0bb0027fb59a3f5aa2d18db0d927c2ffed52cafeef409384c2194fcd5ef3287030895880db24d9c78963cfde7e8319f33fe79f83e4a207322c3c274ad62d811321e9f4c2e90c6cb7be44e2891b4cf185b2c78434a9dba1090389ff603b8af3f17601fdd00098ec0e067bbcae1ffdd46d835d59e9552b,
  0xf3bb02849c1390b38ad89aa1698f113e45198c7de64bf8c5d3acea9426e7e77f724263265bf79c861504fb384b34562e7a4d4595d733fc57873035462576b6ab17f48f347cebaa857cfbdbaade545617b5fe0a19518e4f0bf0e20d377095f87c2ee81a298cccf0687d969497d2d17ee8ba356d93de33498bda43941cbf4009c702ca02a12aa340dd6a2926546fcc8fc8331246b90073ec3bd4393fa0ba462feaf3,
  0xb43836a4633031d36bbe58d474eb9161191461c16fb035b2701a8a0bfd52ec9528c8c48ae807593bf5619fb3f2f049affc6003c21bac64d28c5836878a35458d3b288620599469756dbab4625755469fdd7a30ca1c3671316d85efe153e66371371eed8a52614aa792802cf4c090aad713c884ead5e235ecae376f01a7d8b2e9364fcf53425cc51d3c966f64b294f8f037c97d,
  0xb3234ee227384df576389aca2af6ab40b61e948fefe17ace6b392d845ea74584072a119c8ffce0ccab8f4cca561660a8f41d1566c0070aeed6136c98d77f6808a88a6d43e854b2da106d722976867a927f247149e7f90fea25315fa630,
  0x382923acb7b02e850087f9743830da4a1f6f8264c74fef34ff00ff7d2381b9ab1c2b9fd3f089ccb20088bb9c0a8942ebd511103d8d,
  0x5ef7af7c2aac77424683ab40fee29a1d0e335e78ffc1db1a8cadc24f411b93ef463a94f4730058be912fcc5dc0e9f8592c7eb10933718b87,
  0x2a15a502e7729d78e0f5ff149c3d30027f315421f9bd416c443e386b2dd197cff5f3ddf1f3602c3eea1f68648f83d1d0c0243d4123b530af611602d69a5bc82c1999dc635a71,
  0x18f945af272aded6934f4a68ae2141f9df84fa7eae1c9392ca0295495600dd294bb2951dcefe1a09e1c082bfa01a58f37345fe81984b4f258f0edf0b6fc9609d390109a761828cf5178742fd677f910471d1be1d347eeaf59cb96988720d6b226eaa79fd1aadaa874229bf9ada30b694,
  0x18bebf5c198886526c4d84d6bd578e9338b00b42dad88aaeab92f261b43dc2e37fbb3a67ebdfa0d3d722acb7395a101ed0dabc9f3f47bd5ecc3da38180e81af53ded55eacc87be2609fea0c988521dbd4597a4ef87fc0a2b21ba8298c8d54d4a4f439e764a7bf99c38018beb2ad35908ec8445649bc9e781d0151b33ef9531ef17ff743ac27a9d83440e49cfe0e6026af4b1f09c5067dc85f1d1eeec85958b4bac7c9724b0e4d34d5045183fd2f5cdfda67,
  0x2ba6470d6effe3cc9a743758ef75a32b029e8d0eb1870057067b0f953801663bb74bf64a9c8a27979fc3c34a11931dcf8f541228365831c41ead667ab2226be5359e596c8c5815ebf760bb6c705990773949dd88888ee8dd53e2584414051662c7a531899e6a4bad526a01ecbc64d67ad018c0a7a2c0292832f2f1df196d59bc4f859301c6d0324cf5628169ea7f5f9,
  0x24c92e327ce7bf61303a7f5eef8914563afcfe38827e0ea72a56e554ddc3fe55c19265c1b22e34b84c6eeae7333f900fa98acb95ed6a9ead21a1f87e2c6d7ca165970f776c130783730f35d3d65c7fe8d096245aed1a55a4b168195b4e940fd6bb00a255c119539d8ec5907868a7430f484da8cf255ed17b4c5c5ae345f18d03d93a4d20f51124eb716120df9ec9f5a8c4f1df8c72312cf739ef7d9c,
  0x2626a378e68cd6f49105f422dd0449e7dc61fc7773265456c2981d5c3c6ffccbcdf5aed8d7930a4a0c6f892a4749f6f235893f54af26a2cf3e4a302e8f01bdccd7acdc9b0d61885f0b27c0ba5db1600a2441f853ab04347c18bd2bc8f5ff76a3cb3277cf276731cd5a9bf,
  0x6e375a5bc417829821ae4e4b47a653d65929d153e9c76f17a020989a4fe955e00e0bc84b4024c845251f6b92cd132aab769e2af9e4d1cd1e0e53aef622f5b24d93dec2564493c66a04249511f79290bc3c11368c4,
  0x2f2f8f44fab6832ad6fd42b3525e307e2746e1982ae59bedd4368100ffae1b301b92b72b4cbbd1150d72d506208054a31074ef589ade4485e94ba21180f98419310e576ff848c332f0b3471180d87ca7a7f19d2011dac4fe22f9088c01ccbc10c4a04adf2120e8bf5f9fd5,
  0x1498f03a5fb8b74f58be75b4d8fcb410034c3ecab14870ff6c7604eb367ea21c5db5cfee35253f7623bc04f5a75884bd8c714ab49c6c2e1be7b6e32436fcd90abe1d183ee255989d0ffec6f71712d4f6d29a06c03d6bc6fdc368b7952f1a8e48884439fa594e0ab1084212ce887940dbbd59a99fb72be80623cef2161ce96404a2b39494cecf87f40e2967c95a6afe8d4142941dec84c98f921d8f6680de3f533db61b13d984eeb60a2e37bac0150a5a7bb10f0091d5e992422cf7070cbb516c0abbefb13deef002d3f012869e25,
  0x6a800b413cbed795a7044544cba445f708c9f7b8f4077e3aa5bbdacf32e9d75c518b49438ab7e7cea48cb6b75d520c8915cd1ec7397d78682d414764d11fbf08a3a204deff348e186e5cb417dda133121b3e603ffe0110cffde1e3c442eaa281e5858cd973733fcd5915d1e5fbacf6c045925adda5d9046e24555b27d8a02ecf37f5555ed59e03ab1890fab951a479afdbea11e32c5be9e087542c386853b3d,
  0x444ec2a24f830504582f19c17e4d45617ebc45c757dfb6fef4712aaca78755733d62f031c1905788936d204d4fae7d2539333421e350b356505e2e239d0897f30f23455c4d041838970d53f82ccce6143ed55fe96dc4845d4eee23b4e482418b7fdd68562dce57f54baebd759364f0de8b94a9fbb9e9b4514e027f6abc0eb887742312b999379cbe4df48eb409e41f40124c4f696de1cc1197ffd8c58d3d4c01e4bae53cc88a68cdb539d,
  0xbe195a93941cc5ac3cdf31ba759bd929ad453d8af522d6566440c4c4f4a2ca406fe343895934c4d2f7927901a08ef96244e60455c9357cc21da7a88a2619534d151c376fd974850b0816b4b7a7b808201b617b4dfb28cacd1e8a21323a78d45efa996c5ee738b4e51e15354d54a556b016d5f50abcb6f49c08ac89682ac8f5ddf38037b6aed43f37922febb98b380508780e517a70f,
  0x45bf5281db226c3026a5dcf938e2a3b5fecfa79080b6171515c69ad630c785b2e2fcd2e2ed355c730f4aff718c0bac1ccc6b9a1e2783cedf8e9b963f6942f2ea090952a72e43d894c702b72ddb43a095a0ef32ac856e755958d9ec2d4bee6c08360b8,
  0x14d99ffdca4b39e02914b47c2b7c9825703b51dc20a4c62166e3c0fae18ea642b599b1f9d3ad9497d6c651d35bd342183e5a808ebbbc8b468e9799b1ad19978dd800484f123baded623a743d788d3106c92df71330790b7a6666450fe4979f5ecd63d9607bb1bd6e32a9d,
  0x795614de9063fc96af502cc4ab875d8cdbee6767b9f88d0f5e126b1f1374a2055ff7fdbb35d3e736242c1994406c5b5c86aae02cf3b9626f6861b30e3fd274cd81e6facff72b3e3664e,
  0x6b9a3dc67a8c21b34e3dbef9740581f0b6161fb27215bdfe7717dc9585d0077134719b37fec4afe,
  0x11970b3a600598b0da583d5085d08a074b08b3d32ecf4666ed1f109ea467ee0cfb8fa53f01088829b7ef674e9f39539926dcd808d799a09db628e91e2ac589de862794bf9e2869bc216564bdbd3f8067a0f3abaeb3705732df75bd6f72249cf932a555378547d6c18db30146a9a83824e832358cc8767d9771d6ffec3ded3aadfeb88288adcf9a22eb36a8cb040d60346f88d6a70678931622055eb934ed06cd49840f6396e48b1f52ba8dc8b9a0e8cb7578cb40b8cc94cdbdb85f160e61579fe16258ee3e08d57649d8dee56ad34deea5e8e722d5c5e6a30b2ff92f8f9696b2b409e84880d627799904b74017111170f84072cf4242680af45ec2214d34f686ab455e13fedc8b3f0b0f0a381d16c3cbdc97d8ed1f585ccbda32582c7d4bf4b84d8ff5c74842b8c07811244bdace85df2ff03b86d15d12f7a8303e2240b518d8de56b1d854b1115e5e9ec60437b83ac1965cc3245af2353ec90132d4216464a6,
  0x148cfcda4896aac0b0613c02808660b3bdc4cfe52f41bbb534b86dce86c65572163c0b70f455c4a9206eac2a39f7c3cbe60b4621f9,
  0x1ade96a6164c252a97ba613ba503aadffac6581dcfa4cefba546928badef0ea904061ba2d3b255826164d8c0dc777f878d64635fc47c96349ee
]

set_option maxHeartbeats 120000000 in
theorem master_true : checkMaster allChunks = true := by decide +kernel

theorem not_hasStarCover : ¬ HasStarCover :=
  not_hasStarCover_of_master allChunks master_true

end OMA_Erdos723

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H3_R1_H3_R1.H2 :=
  OMA_Erdos723.not_hasStarCover
