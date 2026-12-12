import OMAStatements.S_mo_233319
import Mathlib

-- Credit: @Halldon
-- Problem: https://mathoverflow.net/questions/233319
-- Uses: #1804243, #1804251, #1804259, #1804270, #1804543

/-!
# A nonpolynomial threshold at c = 15

The conditional c = 14 strategy of @DTitovAI on LeftToSolve inspired
the use of incidence columns and a polynomial obstruction. We work at
c = 15, where the obstruction comes from an integer second difference.

Let B(n) count subsets of size at most three of an n-element set.
Complementing a family built from a balanced bipartition gives a
lower bound B(k+3) + (k+3)^2/4 for odd k. For the upper bound,
keep one representative of each nonconstant column and compress the
complemented rows to a down-set of minimum generators. If the number
of triples missing from it is small, a local counting argument and
sampling force almost all points to have many missing partners in a
bounded set. Counting extensions of pairs then gives a quadratic
deficit from B(k+4). The resulting interval for the threshold rules
out a polynomial, by the eventual sign of its second difference
after subtracting B(k+4).

This concerns the polynomial prediction in the question only.
-/

open Finset OMA.S_mo_233319
namespace Frankl

def base (k : ℕ) : ℕ := 1 + k + k.choose 2 + k.choose 3

def Bot : Prop := ∀ (a s : ℕ), Works 15 (2*a+1) s →
    base (2*a+1+3) + (a+2)^2 < s

def Top : Prop := ∀ L : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∃ s : ℕ, Works 15 k s ∧ s + L*k ≤ base (k+4)

def Thresholds : Prop := ∃ f : Polynomial ℚ, ∀ k : ℕ,
    ∃ s : ℕ, (s : ℚ) = f.eval (k : ℚ) ∧ IsLeast {s | Works 15 k s} s

structure Sys where
  U : Finset ℕ
  G : Finset (Finset ℕ)
  D : Finset (Finset ℕ)
  cl : Finset ℕ → Finset ℕ
  d : ℕ
  d4 : 4 ≤ d
  d9 : d ≤ 9
  lower : ∀ {A B}, A ⊆ B → B ∈ D → A ∈ D
  close : ∀ {A}, A ∈ D → cl A ∈ G
  inj : Set.InjOn cl (↑D : Set (Finset ℕ))
  self : ∀ {A}, A ∈ D → A ⊆ cl A
  mono : ∀ {A B}, A ⊆ cl B → B ∈ D → cl A ⊆ cl B
  cover : ∀ {A}, A ∈ D → cl A ⊆ U
  capD : ∀ A : Finset ℕ, A ∈ G ∨ A.card ≤ d →
    (D.filter fun B => cl B ⊆ A).card ≤ 14
  residual : ∀ A ∈ D, (D.filter fun B => 2 ≤ B.card ∧ B ⊆ cl A).card ≤ 13 - d
  single : ∀ {x}, x ∈ U → ({x} : Finset ℕ) ∈ D
  empty : (∅ : Finset ℕ) ∈ D
  small : ∀ {A}, A ∈ D → A.card ≤ 3

def Sys.miss (S : Sys) : Finset (Finset ℕ) := S.U.powersetCard 3 \ S.D

def Sys.partners (S : Sys) (X : Finset ℕ) (t : ℕ) : Finset ℕ :=
  X.filter fun x => ({t,x} : Finset ℕ) ∉ S.D

def Sys.extensions (S : Sys) (P : Finset ℕ) : Finset ℕ :=
  S.U.filter fun z => z ∉ P ∧ insert z P ∉ S.D


def LocalOK (S : Sys) (L Q : Finset ℕ) : Prop :=
  (∀ T ∈ L.powersetCard 3, T ∈ S.D) ∧
  ∀ P ∈ L.powersetCard 2, ∀ t ∈ S.extensions P, t ∉ Q →
    ∀ b ∈ L, b ∉ P → ({t,b} : Finset ℕ) ∈ S.D

def LocalLemma : Prop := ∀ (S : Sys) (L Q : Finset ℕ), L ⊆ S.U →
  25 ≤ L.card → Q.card < S.d - 4 → LocalOK S L Q → False

def FourLemma : Prop := ∀ (S : Sys) (V Y : Finset ℕ), V ⊆ S.U → Y ⊆ S.U →
  Disjoint V Y → (∀ x ∈ V, S.d - 4 ≤ (S.partners Y x).card) →
  ∀ L ∈ V.powersetCard 4, ∃ P ∈ L.powersetCard 2, S.d - 4 < (S.extensions P).card

def ManyLemma : Prop := ∃ K : ℕ, ∀ S : Sys, K ≤ S.U.card → S.miss.card ≤ 3*S.U.card^2 →
    ∃ V Y : Finset ℕ, V ⊆ S.U ∧ Y ⊆ S.U ∧ Disjoint V Y ∧
      (∀ x ∈ V, S.d - 4 ≤ (S.partners Y x).card) ∧ 999*S.U.card ≤ 1000*V.card

def CountLemma : Prop := ∃ K : ℕ, ∀ (S : Sys) (V Y : Finset ℕ), K ≤ S.U.card →
    V ⊆ S.U → Y ⊆ S.U → Disjoint V Y → (∀ x ∈ V, S.d - 4 ≤ (S.partners Y x).card) →
    999*S.U.card ≤ 1000*V.card → (50*(S.d-4)+1) * S.U.card^2 ≤ 100 * S.miss.card

def Compressed : Prop := ∀ k s : ℕ, ¬ Works 15 k s →
    s = 0 ∨ s ≤ base (k+3) ∨ s ≤ 1 + (k+13) + (k+13).choose 2 ∨
    ∃ S : Sys, S.U.card = k+S.d ∧ s+S.miss.card ≤ base S.U.card



namespace Lower

variable {L R X A B U : Finset ℕ} {z : ℕ}

def triples (X : Finset ℕ) : Finset (Finset ℕ) :=
  X.powersetCard 0 ∪ X.powersetCard 1 ∪ X.powersetCard 2 ∪ X.powersetCard 3

lemma mem_triples : A ∈ triples X ↔ A ⊆ X ∧ A.card ≤ 3 := by
  simp only [triples, mem_union, mem_powersetCard]
  grind

lemma card_triples (X : Finset ℕ) : (triples X).card = base X.card := by
  have h01 : Disjoint (X.powersetCard 0) (X.powersetCard 1) := by
    simp only [disjoint_left, mem_powersetCard]
    grind
  have h2 : Disjoint (X.powersetCard 0 ∪ X.powersetCard 1) (X.powersetCard 2) := by
    simp only [disjoint_left, mem_union, mem_powersetCard]
    grind
  have h3 : Disjoint (X.powersetCard 0 ∪ X.powersetCard 1 ∪ X.powersetCard 2)
      (X.powersetCard 3) := by
    simp only [disjoint_left, mem_union, mem_powersetCard]
    grind
  rw [triples, card_union_of_disjoint h3, card_union_of_disjoint h2, card_union_of_disjoint h01]
  simp [base]

def tiny (L : Finset ℕ) : Finset (Finset ℕ) := insert ∅ (L.powersetCard 1)

lemma mem_tiny : A ∈ tiny L ↔ A ⊆ L ∧ A.card ≤ 1 := by
  rw [tiny, mem_insert, mem_powersetCard]
  constructor
  · rintro (rfl|⟨h,e⟩)
    · simp
    exact ⟨h,e.le⟩
  · rintro ⟨h,e⟩
    rcases Nat.eq_zero_or_pos A.card with he|he
    · exact Or.inl (card_eq_zero.mp he)
    · exact Or.inr ⟨h,by omega⟩

lemma card_tiny (L : Finset ℕ) : (tiny L).card = L.card + 1 := by
  simp [tiny, card_insert_of_notMem, mem_powersetCard]

def boxes (L R : Finset ℕ) : Finset (Finset ℕ) :=
  (tiny L ×ˢ tiny R).image fun p => p.1 ∪ p.2

lemma mem_boxes : U ∈ boxes L R ↔
    ∃ A ⊆ L, ∃ B ⊆ R, A.card ≤ 1 ∧ B.card ≤ 1 ∧ A ∪ B = U := by
  simp only [boxes, mem_image, Prod.exists, mem_product, mem_tiny]
  constructor
  · rintro ⟨C,D,⟨⟨hC,hc⟩,⟨hD,hd⟩⟩,e⟩
    exact ⟨C,hC,D,hD,hc,hd,e⟩
  · rintro ⟨C,hC,D,hD,hc,hd,e⟩
    exact ⟨C,D,⟨⟨hC,hc⟩,⟨hD,hd⟩⟩,e⟩

lemma recover (h : Disjoint L R) (hA : A ⊆ L) (hB : B ⊆ R) :
    (A ∪ B) ∩ L = A ∧ (A ∪ B) ∩ R = B := by
  rw [disjoint_left] at h
  simp only [subset_iff] at hA hB
  constructor <;> ext i <;> simp only [mem_inter,mem_union] <;> grind

lemma card_boxes (h : Disjoint L R) : (boxes L R).card = (L.card+1)*(R.card+1) := by
  unfold boxes
  rw [card_image_of_injOn, card_product, card_tiny, card_tiny]
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd e
  simp only [mem_coe,mem_product,mem_tiny] at hab hcd
  change a ∪ b = c ∪ d at e
  obtain ⟨ha,hb⟩ := recover h hab.1.1 hab.2.1
  obtain ⟨hc,hd⟩ := recover h hcd.1.1 hcd.2.1
  rw [e] at ha hb
  exact Prod.ext (ha.symm.trans hc) (hb.symm.trans hd)

lemma box_info (h : A ∈ boxes L R) : A ⊆ L ∪ R ∧ A.card ≤ 2 := by
  obtain ⟨C,hC,D,hD,h1,h2,rfl⟩ := mem_boxes.mp h
  refine ⟨union_subset_union hC hD, ?_⟩
  exact (card_union_le _ _).trans (by omega)

lemma restrict_box (h : A ∈ boxes L R) (hs : A ⊆ U) :
    A ∈ boxes (L ∩ U) (R ∩ U) := by
  obtain ⟨C,hC,D,hD,h1,h2,rfl⟩ := mem_boxes.mp h
  exact mem_boxes.mpr ⟨C,subset_inter hC (subset_union_left.trans hs),D,
    subset_inter hD (subset_union_right.trans hs),h1,h2,rfl⟩

lemma box_down (h : A ∈ boxes L R) (hsub : B ⊆ A) : B ∈ boxes L R := by
  obtain ⟨C,hC,D,hD,h1,h2,rfl⟩ := mem_boxes.mp h
  refine mem_boxes.mpr ⟨B ∩ C,inter_subset_right.trans hC,B ∩ D,inter_subset_right.trans hD,
    (card_le_card inter_subset_right).trans h1,(card_le_card inter_subset_right).trans h2,?_⟩
  rw [← inter_union_distrib_left, inter_eq_left.mpr hsub]

def tops (z : ℕ) (X : Finset ℕ) : Finset (Finset ℕ) :=
  (triples X).image (insert z)

lemma card_tops (hz : z ∉ X) : (tops z X).card = base X.card := by
  unfold tops
  rw [card_image_of_injOn, card_triples]
  intro A hA B hB e
  have ha := (mem_triples.mp hA).1
  have hb := (mem_triples.mp hB).1
  have ea : z ∉ A := fun h => hz (ha h)
  have eb : z ∉ B := fun h => hz (hb h)
  have he := congrArg (fun S : Finset ℕ => S.erase z) e
  simpa only [erase_insert ea, erase_insert eb] using he

lemma top_info (h : A ∈ tops z X) : z ∈ A ∧ A ⊆ insert z X ∧ A.card ≤ 4 := by
  obtain ⟨B,hB,rfl⟩ := mem_image.mp h
  obtain ⟨hs,hc⟩ := mem_triples.mp hB
  exact ⟨mem_insert_self _ _, insert_subset_insert z hs, (card_insert_le _ _).trans (by omega)⟩

lemma mk_top (hz : z ∈ A) (hs : A ⊆ insert z X) (hc : A.card ≤ 4) :
    A ∈ tops z X := by
  apply mem_image.mpr
  refine ⟨A.erase z,mem_triples.mpr ⟨?_,?_⟩,insert_erase hz⟩
  · exact (erase_subset_erase z hs).trans (erase_insert_subset _ _)
  · rw [card_erase_of_mem hz]
    omega

def full (z : ℕ) (L R : Finset ℕ) : Finset (Finset ℕ) :=
  tops z (L ∪ R) ∪ boxes L R

lemma full_info (h : A ∈ full z L R) : A ⊆ insert z (L ∪ R) ∧ A.card ≤ 4 := by
  rcases mem_union.mp h with ha|ha
  · exact (top_info ha).2
  · obtain ⟨hs,hc⟩ := box_info ha
    exact ⟨hs.trans (subset_insert _ _),by omega⟩

lemma full_inter (ha : A ∈ full z L R) (hb : B ∈ full z L R) :
    A ∩ B ∈ full z L R := by
  rcases mem_union.mp ha with ha|ha
  · rcases mem_union.mp hb with hb|hb
    · obtain ⟨hma,hsa,hca⟩ := top_info ha
      have hmb := (top_info hb).1
      exact mem_union.mpr (.inl (mk_top (mem_inter.mpr ⟨hma,hmb⟩)
        (inter_subset_left.trans hsa) ((card_le_card inter_subset_left).trans hca)))
    · exact mem_union.mpr (.inr (box_down hb inter_subset_right))
  · exact mem_union.mpr (.inr (box_down ha inter_subset_left))

lemma card_full (hd : Disjoint L R) (hz : z ∉ L ∪ R) :
    (full z L R).card = base (L ∪ R).card + (L.card+1)*(R.card+1) := by
  have h : Disjoint (tops z (L ∪ R)) (boxes L R) := by
    rw [disjoint_left]
    exact fun _ ha hb => hz ((box_info hb).1 (top_info ha).1)
  rw [full, card_union_of_disjoint h, card_tops hz,card_boxes hd]

lemma trace_box (hd : Disjoint L R) (hz : z ∉ L ∪ R) (hU : U.card ≤ 4) :
    ((boxes L R).filter (· ⊆ U)).card ≤ if z ∈ U then 6 else 9 := by
  have hsub : (boxes L R).filter (· ⊆ U) ⊆ boxes (L ∩ U) (R ∩ U) := by
    intro A ha
    obtain ⟨hb,hs⟩ := mem_filter.mp ha
    exact restrict_box hb hs
  have hd' : Disjoint (L ∩ U) (R ∩ U) :=
    hd.mono inter_subset_left inter_subset_left
  have ha : (L ∩ U) ∪ (R ∩ U) ⊆ U.erase z := by
    intro i hi
    simp only [mem_union,mem_inter] at hi
    simp only [mem_erase]
    simp only [mem_union,not_or] at hz
    grind
  have he := card_le_card ha
  rw [card_union_of_disjoint hd'] at he
  refine (card_le_card hsub).trans ?_
  rw [card_boxes hd']
  by_cases h : z ∈ U
  · rw [if_pos h]
    rw [card_erase_of_mem h] at he
    have hb : (L ∩ U).card + (R ∩ U).card ≤ 3 := by omega
    generalize (L ∩ U).card = i at hb ⊢
    have hi : i ≤ 4 := by omega
    interval_cases i <;> omega
  · rw [if_neg h]
    have hb : (L ∩ U).card + (R ∩ U).card ≤ 4 :=
      he.trans ((card_le_card (erase_subset _ _)).trans hU)
    generalize (L ∩ U).card = i at hb ⊢
    have hi : i ≤ 4 := by omega
    interval_cases i <;> omega

lemma trace_top (hU : U.card ≤ 4) (X : Finset ℕ) (z : ℕ) :
    ((tops z X).filter (· ⊆ U)).card ≤ if z ∈ U then 8 else 0 := by
  by_cases h : z ∈ U
  · rw [if_pos h]
    have hs : (tops z X).filter (· ⊆ U) ⊆ (U.erase z).powerset.image (insert z) := by
      intro A ha
      obtain ⟨ht,hsub⟩ := mem_filter.mp ha
      exact mem_image.mpr ⟨A.erase z, mem_powerset.mpr (erase_subset_erase z hsub),
        insert_erase (top_info ht).1⟩
    refine (card_le_card hs).trans (card_image_le.trans ?_)
    rw [card_powerset, card_erase_of_mem h]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : U.card - 1 ≤ 3)).trans
      (by decide)
  · rw [if_neg h]
    have he : (tops z X).filter (· ⊆ U) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro A ha
      obtain ⟨ht,hsub⟩ := mem_filter.mp ha
      exact h (hsub (top_info ht).1)
    simp [he]

lemma trace (hd : Disjoint L R) (hz : z ∉ L ∪ R) (hU : U.card ≤ 4) :
    ((full z L R).filter (· ⊆ U)).card ≤ 14 := by
  rw [full, filter_union]
  have h₁ := trace_top hU (L ∪ R) z
  have h₂ := trace_box hd hz hU
  refine (card_union_le _ _).trans ?_
  by_cases h : z ∈ U
  · rw [if_pos h] at h₁ h₂
    omega
  · rw [if_neg h] at h₁ h₂
    omega

lemma avoid {k s : ℕ} {G : Finset (Finset ℕ)} {Ω : Finset ℕ}
    (hΩ : Ω.card = k + 4) (hG : ∀ A ∈ G, A ⊆ Ω ∧ A.card ≤ 4)
    (hi : ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G)
    (ht : ∀ U : Finset ℕ, U.card ≤ 4 → (G.filter (· ⊆ U)).card ≤ 14)
    (hw : Works 15 k s) : G.card < s := by
  by_contra! hs
  let f := fun A : Finset ℕ => Ω \ A
  let F := G.image f
  have hF : F.card = G.card := by
    apply card_image_of_injOn
    intro A hA B hB e
    have he := congrArg f e
    simpa only [f,Finset.sdiff_sdiff_eq_self (hG A hA).1,Finset.sdiff_sdiff_eq_self (hG B hB).1] using he
  have hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F := by
    intro A ha B hb
    obtain ⟨C,hc,rfl⟩ := mem_image.mp ha
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hb
    refine mem_image.mpr ⟨C ∩ D,hi _ hc _ hd,?_⟩
    ext i
    simp only [f,mem_sdiff,mem_inter,mem_union]
    tauto
  have hbig : ∀ A ∈ F, k ≤ A.card := by
    intro A ha
    obtain ⟨C,hc,rfl⟩ := mem_image.mp ha
    obtain ⟨h₁,h₂⟩ := hG C hc
    change k ≤ (Ω \ C).card
    rw [card_sdiff_of_subset h₁,hΩ]
    omega
  have hc : s ≤ (F.filter fun A => k ≤ A.card).card := by
    rw [filter_eq_self.mpr hbig,hF]
    exact hs
  obtain ⟨T,hT,h15,S,hS,hsT⟩ := hw F hu hc
  obtain ⟨A,ha⟩ := card_pos.mp (by omega : 0 < T.card)
  have hsub : S ⊆ Ω := by
    apply (hsT A ha).trans
    obtain ⟨C,_,rfl⟩ := mem_image.mp (hT ha)
    exact sdiff_subset
  have hu' : (Ω \ S).card ≤ 4 := by
    rw [card_sdiff_of_subset hsub,hΩ]
    omega
  have hm : T ⊆ (G.filter (· ⊆ Ω \ S)).image f := by
    intro B hb
    have hsB := hsT B hb
    obtain ⟨C,hC,rfl⟩ := mem_image.mp (hT hb)
    refine mem_image.mpr ⟨C,mem_filter.mpr ⟨hC,?_⟩,rfl⟩
    intro x hx
    exact mem_sdiff.mpr ⟨(hG _ hC).1 hx, fun h => (mem_sdiff.mp (hsB h)).2 hx⟩
  have hc' : T.card ≤ 14 := (card_le_card hm).trans (card_image_le.trans (ht _ hu'))
  omega

end Lower

theorem lower : Bot := by
  intro a s hw
  let L := range (a+2)
  let R := Ico (a+2) (2*a+4)
  let z := 2*a+4
  have hd : Disjoint L R := by
    simp only [L,R,disjoint_left,mem_range,mem_Ico]
    omega
  have hz : z ∉ L ∪ R := by
    simp only [z,L,R,mem_union,mem_range,mem_Ico]
    omega
  have hL : L.card = a+2 := card_range _
  have hR : R.card = a+2 := by
    rw [show R = Ico (a+2) (2*a+4) from rfl, Nat.card_Ico]
    omega
  have hx : (L ∪ R).card = 2*a+1+3 := by
    rw [card_union_of_disjoint hd,hL,hR]
    omega
  have hΩ : (insert z (L ∪ R)).card = 2*a+1+4 := by
    rw [card_insert_of_notMem hz,hx]
  have h := Lower.avoid (G := Lower.full z L R) hΩ
    (fun _ ha => Lower.full_info ha) (fun _ ha _ hb => Lower.full_inter ha hb)
    (fun _ hu => Lower.trace hd hz hu) hw
  rw [Lower.card_full hd hz,hx,hL,hR] at h
  exact lt_of_le_of_lt (Nat.add_le_add_left (by nlinarith) _) h


namespace Compress

abbrev Fam := Finset (Finset ℕ)

structure Raw (k : ℕ) where
  U : Finset ℕ
  G : Fam
  sub : ∀ {A}, A ∈ G → A ⊆ U
  inter : ∀ {A B}, A ∈ G → B ∈ G → A ∩ B ∈ G
  empty : (∅ : Finset ℕ) ∈ G
  occurs : ∀ {x}, x ∈ U → ∃ A ∈ G, x ∈ A
  sep : ∀ {x y}, x ∈ U → y ∈ U → (∀ A ∈ G, x ∈ A ↔ y ∈ A) → x = y
  cap : ∀ T : Finset ℕ, T ∈ G ∨ T.card ≤ U.card - k →
      (G.filter fun A => A ⊆ T).card ≤ 14

variable {F : Fam} {U A B : Finset ℕ} {k : ℕ}

def Keeps (F : Fam) (U : Finset ℕ) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, U \ B ⊆ U \ A → A ⊆ B

lemma minimal (F : Fam) : ∃ U : Finset ℕ, Keeps F U ∧
    ∀ x ∈ U, ∃ A ∈ F, ∃ B ∈ F, x ∈ A ∧ x ∉ B ∧
      ∀ y ∈ U, y ∈ A → y ∉ B → y = x := by
  classical
  let X := F.biUnion id
  have hX : Keeps F X := by
    intro A hA B _ hsub a ha
    by_contra h
    exact (mem_sdiff.mp (hsub (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨A,hA,ha⟩, h⟩))).2 ha
  obtain ⟨U,hU,hmin⟩ := exists_min_image (X.powerset.filter (Keeps F)) card
    ⟨X, mem_filter.mpr ⟨mem_powerset_self _,hX⟩⟩
  obtain ⟨hsub,hkeep⟩ := mem_filter.mp hU
  refine ⟨U,hkeep,fun x hx => ?_⟩
  have he : ¬ Keeps F (U.erase x) := by
    intro h
    exact (card_erase_lt_of_mem hx).not_ge
      (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr
        ((erase_subset _ _).trans (mem_powerset.mp hsub)),h⟩))
  unfold Keeps at he
  push Not at he
  obtain ⟨A,hA,B,hB,he,hn⟩ := he
  have hxy : ∀ y ∈ U, y ∈ A → y ∉ B → y = x := by
    intro y hy hyA hyB
    by_contra hn'
    exact (mem_sdiff.mp (he (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hn',hy⟩,hyB⟩))).2 hyA
  have hb := mt (hkeep A hA B hB) hn
  obtain ⟨y,hy,hya⟩ := not_subset.mp hb
  obtain ⟨hy,hyB⟩ := mem_sdiff.mp hy
  have hyA : y ∈ A := by_contra fun h => hya (mem_sdiff.mpr ⟨hy,h⟩)
  have := hxy y hy hyA hyB
  subst y
  exact ⟨A,hA,B,hB,hyA,hyB,hxy⟩


def Sparse (F : Fam) (k : ℕ) : Prop :=
  ∀ T : Finset ℕ, k ≤ T.card → (F.filter fun A => T ⊆ A).card ≤ 14

lemma makeRaw (hF : F.Nonempty) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hk : ∀ A ∈ F, k ≤ A.card) (hs : Sparse F k) :
    ∃ R : Raw k, R.G.card = F.card := by
  obtain ⟨U,hkeep,hmin⟩ := minimal F
  let G := F.image fun A => U \ A
  have hi : Set.InjOn (fun A => U \ A) (↑F : Set (Finset ℕ)) := by
    intro A ha B hb e
    exact Subset.antisymm (hkeep A ha B hb (le_of_eq e.symm)) (hkeep B hb A ha (le_of_eq e))
  have he : (∅ : Finset ℕ) ∈ G := by
    obtain ⟨M,hm,hmax⟩ := exists_max_image F card hF
    apply mem_image.mpr
    refine ⟨M,hm,sdiff_eq_empty_iff_subset.mpr ?_⟩
    intro x hx
    obtain ⟨A,ha,_,_,hxa,_⟩ := hmin x hx
    have eq := eq_of_subset_of_card_le subset_union_left (hmax _ (hu M hm A ha))
    exact eq.symm ▸ (mem_union.mpr (Or.inr hxa) : x ∈ M ∪ A)
  refine ⟨⟨U,G,?_,?_,he,?_,?_,?_⟩, card_image_iff.mpr hi⟩
  · intro A ha
    obtain ⟨B,_,rfl⟩ := mem_image.mp ha
    exact sdiff_subset
  · intro A B ha hb
    obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨X ∪ Y,hu _ hx _ hy,sdiff_union_distrib _ _ _⟩
  · intro x hx
    obtain ⟨_,_,B,hb,_,hxb,_⟩ := hmin x hx
    exact ⟨_,mem_image_of_mem _ hb,mem_sdiff.mpr ⟨hx,hxb⟩⟩
  · intro x y hx hy hxy
    obtain ⟨A,ha,B,hb,hxa,hxb,hm⟩ := hmin x hx
    refine (hm y hy ?_ ?_).symm
    · by_contra hn
      exact (mem_sdiff.mp ((hxy _ (mem_image_of_mem _ ha)).mpr (mem_sdiff.mpr ⟨hy,hn⟩))).2 hxa
    · exact (mem_sdiff.mp ((hxy _ (mem_image_of_mem _ hb)).mp (mem_sdiff.mpr ⟨hx,hxb⟩))).2
  · intro T ht
    suffices ∃ S : Finset ℕ, k ≤ S.card ∧ ∀ A ∈ F, U \ A ⊆ T → S ⊆ A by
      obtain ⟨S,hks,h⟩ := this
      refine le_trans (card_le_card_of_surjOn (fun A => U \ A) ?_) (hs S hks)
      intro R hr
      obtain ⟨hr,hsub⟩ := mem_filter.mp hr
      obtain ⟨A,ha,rfl⟩ := mem_image.mp hr
      exact ⟨A,mem_filter.mpr ⟨ha,h A ha hsub⟩,rfl⟩
    have hh : T ∈ G ∨ T.card + k ≤ U.card := by
      rcases ht with h | h
      · exact Or.inl h
      · by_cases h0 : T.card = 0
        · rw [card_eq_zero.mp h0]
          exact Or.inl he
        · exact Or.inr (by omega)
    rcases hh with h | h
    · obtain ⟨B,hb,rfl⟩ := mem_image.mp h
      exact ⟨B,hk B hb, fun A ha h => hkeep B hb A ha h⟩
    · refine ⟨U \ T,le_trans (by omega) (le_card_sdiff T U),?_⟩
      intro A _ h x hx
      obtain ⟨hx,hxt⟩ := mem_sdiff.mp hx
      by_contra hxa
      exact hxt (h (mem_sdiff.mpr ⟨hx,hxa⟩))


namespace Raw
variable (R : Raw k)

def cl (A : Finset ℕ) : Finset ℕ := R.U.filter fun x => ∀ B ∈ R.G, A ⊆ B → x ∈ B

lemma cl_sub (A : Finset ℕ) : R.cl A ⊆ R.U := filter_subset _ _

lemma self (h : A ⊆ R.U) : A ⊆ R.cl A :=
  fun _ hx => mem_filter.mpr ⟨h hx, fun _ _ h' => h' hx⟩

lemma least (h : B ∈ R.G) (ht : A ⊆ B) : R.cl A ⊆ B :=
  fun _ hx => (mem_filter.mp hx).2 _ h ht

lemma closes (h : B ∈ R.G) (ht : A ⊆ B) : R.cl A ∈ R.G := by
  obtain ⟨M,hM,hmin⟩ := exists_min_image (R.G.filter fun T => A ⊆ T) card
    ⟨B, mem_filter.mpr ⟨h,ht⟩⟩
  obtain ⟨hm,ham⟩ := mem_filter.mp hM
  suffices R.cl A = M from this.symm ▸ hm
  apply Subset.antisymm (R.least hm ham)
  intro x hx
  refine mem_filter.mpr ⟨R.sub hm hx,fun X hx' hax => ?_⟩
  have he : M ∩ X = M := eq_of_subset_of_card_le inter_subset_left
    (hmin _ (mem_filter.mpr ⟨R.inter hm hx',subset_inter ham hax⟩))
  exact (mem_inter.mp (he.symm ▸ hx : x ∈ M ∩ X)).2

lemma fixed (h : A ∈ R.G) : R.cl A = A :=
  Subset.antisymm (R.least h (Subset.refl _)) (R.self (R.sub h))

lemma sg {x : ℕ} (hx : x ∈ R.U) : R.cl {x} ∈ R.G := by
  obtain ⟨A,ha,hxa⟩ := R.occurs hx
  exact R.closes ha (singleton_subset_iff.mpr hxa)

lemma sg_eq {x y : ℕ} (hx : x ∈ R.U) (hy : y ∈ R.U)
    (e : R.cl {x} = R.cl {y}) : x = y := by
  apply R.sep hx hy
  intro A ha
  have hh (z : ℕ) (hz : z ∈ R.U) : z ∈ A ↔ R.cl {z} ⊆ A :=
    ⟨fun h => R.least ha (singleton_subset_iff.mpr h),
     fun h => singleton_subset_iff.mp ((R.self (singleton_subset_iff.mpr hz)).trans h)⟩
  rw [hh x hx,hh y hy,e]

def cost (A : Finset ℕ) : ℕ :=
  A.card * ((∑ i ∈ R.U, 2 ^ i) + 1) + ∑ i ∈ A, 2 ^ i

lemma cost_card (h : R.cost A ≤ R.cost B) (hb : B ⊆ R.U) :
    A.card ≤ B.card := by
  by_contra! hn
  have ht := Nat.mul_le_mul_right ((∑ i ∈ R.U, 2 ^ i) + 1) hn
  rw [Nat.succ_mul] at ht
  have hl : (∑ i ∈ B, 2 ^ i) ≤ ∑ i ∈ R.U, (2 : ℕ) ^ i := sum_le_sum_of_subset hb
  unfold cost at h
  omega

lemma cost_inj (ha : A ⊆ R.U) (hb : B ⊆ R.U) (h : R.cost A = R.cost B) : A = B := by
  have he := le_antisymm (R.cost_card h.le hb) (R.cost_card h.ge ha)
  unfold cost at h
  rw [he] at h
  exact geomSum_injective le_rfl (Nat.add_left_cancel h)


lemma cost_union (A B : Finset ℕ) : R.cost (A ∪ B) ≤ R.cost A + R.cost B := by
  unfold cost
  have ht := Nat.mul_le_mul_right ((∑ i ∈ R.U, (2 : ℕ)^i) + 1) (card_union_le A B)
  rw [add_mul] at ht
  have hu := sum_union_inter (s₁ := A) (s₂ := B) (f := fun i => (2 : ℕ)^i)
  omega

lemma cost_diff (h : A ⊆ B) : R.cost (B \ A) + R.cost A = R.cost B := by
  unfold cost
  rw [add_add_add_comm, ← add_mul, sum_sdiff h, card_sdiff_add_card_eq_card h]

def gens : Fam :=
  R.U.powerset.filter fun A => R.cl A ∈ R.G ∧
    ∀ B ∈ R.U.powerset, R.cl B = R.cl A → R.cost A ≤ R.cost B

lemma subset (h : A ∈ R.gens) : A ⊆ R.U := mem_powerset.mp (mem_filter.mp h).1

lemma close (h : A ∈ R.gens) : R.cl A ∈ R.G := (mem_filter.mp h).2.1

lemma opt (h : A ∈ R.gens) (hb : B ⊆ R.U) (e : R.cl B = R.cl A) :
    R.cost A ≤ R.cost B := (mem_filter.mp h).2.2 B (mem_powerset.mpr hb) e

lemma inj : Set.InjOn R.cl (↑R.gens : Set (Finset ℕ)) :=
  fun _ ha _ hb eq => R.cost_inj (R.subset ha) (R.subset hb)
    (le_antisymm (R.opt ha (R.subset hb) eq.symm) (R.opt hb (R.subset ha) eq))

lemma surj (h : A ∈ R.G) : ∃ T ∈ R.gens, R.cl T = A := by
  obtain ⟨T,hT,hmin⟩ := exists_min_image (R.U.powerset.filter fun B => R.cl B = A) R.cost
    ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (R.sub h),R.fixed h⟩⟩
  obtain ⟨ht,e⟩ := mem_filter.mp hT
  exact ⟨T,mem_filter.mpr ⟨ht,e.symm ▸ h,fun B hb eq =>
    hmin B (mem_filter.mpr ⟨hb,eq.trans e⟩)⟩,e⟩

lemma equip : R.gens.card = R.G.card := by
  have e : R.gens.image R.cl = R.G := by
    ext A
    rw [mem_image]
    exact ⟨by rintro ⟨T,hT,rfl⟩; exact R.close hT, R.surj⟩
  exact (card_image_iff.mpr R.inj).symm.trans (congrArg card e)

lemma lower (h : A ⊆ B) (hb : B ∈ R.gens) : A ∈ R.gens := by
  have ha := h.trans (R.subset hb)
  have hb' := R.self (R.subset hb)
  refine mem_filter.mpr ⟨mem_powerset.mpr ha, R.closes (R.close hb) (h.trans hb'), ?_⟩
  intro T ht eq
  let X := B \ A ∪ T
  have ht' := mem_powerset.mp ht
  have hx : X ⊆ R.U := union_subset (sdiff_subset.trans (R.subset hb)) ht'
  have hxb : X ⊆ R.cl B := union_subset (sdiff_subset.trans hb')
    ((R.self ht').trans (eq ▸ R.least (R.close hb) (h.trans hb') : R.cl T ⊆ R.cl B))
  have hxe : R.cl X = R.cl B := by
    refine Subset.antisymm (R.least (R.close hb) hxb) (R.least (R.closes (R.close hb) hxb) ?_)
    have htX : T ⊆ R.cl X := subset_union_right.trans (R.self hx)
    have haX : A ⊆ R.cl X := (R.self ha).trans (by
      rw [← eq]
      exact R.least (R.closes (R.close hb) hxb) htX)
    exact (sdiff_union_of_subset h) ▸
      (union_subset (subset_union_left.trans (R.self hx)) haX : B \ A ∪ A ⊆ R.cl X)
  have hm := (R.opt hb hx hxe).trans (R.cost_union (B \ A) T)
  exact Nat.le_of_add_le_add_left ((R.cost_diff h).le.trans hm)


lemma nil : (∅ : Finset ℕ) ∈ R.gens := by
  obtain ⟨A,ha,_⟩ := R.surj R.empty
  exact R.lower (empty_subset _) ha

lemma singleton {x : ℕ} (hx : x ∈ R.U) : ({x} : Finset ℕ) ∈ R.gens := by
  obtain ⟨T,ht,e⟩ := R.surj (R.sg hx)
  have hs : ({x} : Finset ℕ) ⊆ R.U := singleton_subset_iff.mpr hx
  have hl := R.cost_card (R.opt ht hs e.symm) hs
  have hn : T ≠ ∅ := by
    rintro rfl
    have hx' := (R.self hs) (mem_singleton_self x)
    rw [← e,R.fixed R.empty] at hx'
    exact notMem_empty x hx'
  obtain ⟨y,rfl⟩ := card_eq_one.mp (show T.card = 1 from
    le_antisymm (hl.trans (card_singleton _).le) (card_pos.mpr (nonempty_iff_ne_empty.mpr hn)))
  rwa [← R.sg_eq (singleton_subset_iff.mp (R.subset ht)) hx e]

def below (A : Finset ℕ) : Fam := R.gens.filter fun B => R.cl B ⊆ A

lemma capD (T : Finset ℕ) (h : T ∈ R.G ∨ T.card ≤ R.U.card - k) :
    (R.below T).card ≤ 14 := by
  refine le_trans (card_le_card_of_injOn R.cl ?_ ?_) (R.cap T h)
  · intro A ha
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨R.close h₁,h₂⟩
  · exact R.inj.mono (show ↑(R.below T) ⊆ (↑R.gens : Set (Finset ℕ)) from
      fun _ ha => (mem_filter.mp ha).1)

lemma small (ha : A ∈ R.gens) : A.card ≤ 3 := by
  have hsub : A.powerset ⊆ R.below (R.cl A) := by
    intro B hb
    have h := mem_powerset.mp hb
    exact mem_filter.mpr ⟨R.lower h ha,R.least (R.close ha) (h.trans (R.self (R.subset ha)))⟩
  have h := (card_le_card hsub).trans (R.capD _ (Or.inl (R.close ha)))
  rw [card_powerset] at h
  by_contra! hn
  exact (by decide : ¬ (2:ℕ)^4 ≤ 14)
    ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hn).trans h)

lemma step (hlt : A.card < R.U.card) :
    ∃ x ∈ R.U, x ∉ A ∧ (R.below A).card + 1 ≤ (R.below (insert x A)).card := by
  have hd : (R.U \ A).Nonempty := card_pos.mp <| lt_of_lt_of_le
    (Nat.sub_pos_of_lt hlt) (le_card_sdiff A R.U)
  obtain ⟨x,hx,hmin⟩ := exists_min_image _ (fun x => (R.cl {x}).card) hd
  obtain ⟨hx,hxa⟩ := mem_sdiff.mp hx
  have hsg : R.cl {x} ⊆ insert x A := by
    intro y hy
    by_cases ha : y ∈ A
    · exact mem_insert_of_mem ha
    have hyu := R.cl_sub _ hy
    have he := eq_of_subset_of_card_le (R.least (R.sg hx) (singleton_subset_iff.mpr hy))
      (hmin _ (mem_sdiff.mpr ⟨hyu,ha⟩))
    exact mem_insert.mpr (Or.inl (R.sg_eq hyu hx he))
  have hin : ({x} : Finset ℕ) ∉ R.below A := fun hs =>
    hxa ((mem_filter.mp hs).2 (R.self (singleton_subset_iff.mpr hx) (mem_singleton_self _)))
  refine ⟨x,hx,hxa,?_⟩
  rw [← card_insert_of_notMem hin]
  apply card_le_card
  refine insert_subset (mem_filter.mpr ⟨R.singleton hx,hsg⟩) ?_
  intro B hb
  exact mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.trans (subset_insert _ _)⟩

lemma grow (n : ℕ) (ha : A ⊆ R.U) (h : A.card + n = R.U.card - k) :
    (R.below A).card + n ≤ 14 := by
  induction n generalizing A with
  | zero => exact R.capD _ (Or.inr h.le)
  | succ n ih =>
    obtain ⟨x,hx,hxA,hle⟩ := R.step (A := A) (by omega)
    have ht := ih (insert_subset hx ha) (by rw [card_insert_of_notMem hxA]; omega)
    omega


def multi (A : Finset ℕ) : Fam := R.gens.filter fun B => 2 ≤ B.card ∧ B ⊆ A

lemma rem (ha : A ∈ R.G) :
    (R.multi A).card + 1 + (R.U.card - k) ≤ 14 := by
  have h : Lower.tiny A ∪ R.multi A ⊆ R.below A := by
    intro B hb
    rcases mem_union.mp hb with ht | ht
    · obtain ⟨hba,hl⟩ := Lower.mem_tiny.mp ht
      refine mem_filter.mpr ⟨?_,R.least ha hba⟩
      rcases Nat.eq_zero_or_pos B.card with h | h
      · rw [card_eq_zero.mp h]
        exact R.nil
      obtain ⟨x,rfl⟩ := card_eq_one.mp (by omega : B.card = 1)
      exact R.singleton (R.sub ha (singleton_subset_iff.mp hba))
    · obtain ⟨hg,_,hba⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨hg,R.least ha hba⟩
  have hd : Disjoint (Lower.tiny A) (R.multi A) := by
    apply disjoint_left.mpr
    intro B ht hm
    exact Nat.not_lt_of_ge (Lower.mem_tiny.mp ht).2 (mem_filter.mp hm).2.1
  have ht := card_le_card h
  rw [card_union_of_disjoint hd,Lower.card_tiny] at ht
  by_cases he : R.U.card - k ≤ A.card
  · have := R.capD A (Or.inl ha)
    omega
  · have := R.grow (R.U.card - k - A.card) (R.sub ha) (by omega)
    omega

lemma d13 : R.U.card - k ≤ 13 := by
  have := R.rem R.empty
  omega

lemma d9 (ha : A ∈ R.gens) (hc : A.card = 3) : R.U.card - k ≤ 9 := by
  have ht : insert A (A.powersetCard 2) ⊆ R.multi (R.cl A) := by
    apply insert_subset
    · exact mem_filter.mpr ⟨ha,by omega,R.self (R.subset ha)⟩
    intro B hb
    obtain ⟨h,e⟩ := mem_powersetCard.mp hb
    exact mem_filter.mpr ⟨R.lower h ha,e.ge,h.trans (R.self (R.subset ha))⟩
  have hn : A ∉ A.powersetCard 2 := by simp [hc]
  have hh := card_le_card ht
  rw [card_insert_of_notMem hn,card_powersetCard,hc] at hh
  have := R.rem (R.close ha)
  have : Nat.choose 3 2 = 3 := by decide
  omega

def sys (h4 : 4 ≤ R.U.card - k) (h9 : R.U.card - k ≤ 9) : Sys where
  U := R.U
  G := R.G
  D := R.gens
  cl := R.cl
  d := R.U.card - k
  d4 := h4
  d9 := h9
  lower := R.lower
  close := R.close
  inj := R.inj
  self h := R.self (R.subset h)
  mono h hb := R.least (R.close hb) h
  cover _ := R.cl_sub _
  capD := R.capD
  residual A ha := by
    have h := R.rem (R.close ha)
    change (R.multi (R.cl A)).card ≤ 13 - (R.U.card - k)
    omega
  single := R.singleton
  empty := R.nil
  small := R.small


lemma bound : R.G.card + (R.U.powersetCard 3 \ R.gens).card ≤ base R.U.card := by
  rw [← R.equip,← card_union_of_disjoint disjoint_sdiff,← Lower.card_triples]
  apply card_le_card
  apply union_subset
  · exact fun _ h => Lower.mem_triples.mpr ⟨R.subset h,R.small h⟩
  · intro B hb
    obtain ⟨h,e⟩ := mem_powersetCard.mp (mem_sdiff.mp hb).1
    exact Lower.mem_triples.mpr ⟨h,e.le⟩

lemma noTriple (h : ¬ ∃ A ∈ R.gens, A.card = 3) :
    R.G.card ≤ 1 + (k+13) + (k+13).choose 2 := by
  have hs : R.gens ⊆ Lower.tiny R.U ∪ R.U.powersetCard 2 := by
    intro B hb
    have hl := R.small hb
    have hn : B.card ≠ 3 := fun he => h ⟨B,hb,he⟩
    by_cases h2 : B.card = 2
    · exact mem_union.mpr (Or.inr (mem_powersetCard.mpr ⟨R.subset hb,h2⟩))
    exact mem_union.mpr (Or.inl (Lower.mem_tiny.mpr ⟨R.subset hb,by omega⟩))
  have hc := (card_le_card hs).trans (card_union_le _ _)
  rw [R.equip,Lower.card_tiny,card_powersetCard] at hc
  have := R.d13
  have := Nat.choose_le_choose 2 (show R.U.card ≤ k+13 from by omega)
  omega

end Raw
end Compress

theorem compressed : Compressed := by
  intro k s hw
  unfold Works at hw
  push Not at hw
  obtain ⟨F,hu,hc,hno⟩ := hw
  let H := F.filter fun A => k ≤ A.card
  change s ≤ H.card at hc
  by_cases h0 : s = 0
  · exact Or.inl h0
  have hn : H.Nonempty := card_pos.mp (by omega)
  have hl : ∀ A ∈ H, ∀ B ∈ H, A ∪ B ∈ H := by
    intro A ha B hb
    exact mem_filter.mpr ⟨hu A (mem_filter.mp ha).1 B (mem_filter.mp hb).1,
      (mem_filter.mp ha).2.trans (card_le_card subset_union_left)⟩
  have hs : Compress.Sparse H k := by
    intro T hT
    by_contra! h
    obtain ⟨X,hX,e⟩ := exists_subset_card_eq h
    obtain ⟨A,ha,hn⟩ := hno X ((hX.trans (filter_subset _ _)).trans (filter_subset _ _))
      e T hT
    exact hn (mem_filter.mp (hX ha)).2
  obtain ⟨R,he⟩ := Compress.makeRaw hn hl (fun _ ha => (mem_filter.mp ha).2) hs
  rw [← he] at hc
  right
  by_cases hd : R.U.card ≤ k+3
  · left
    have := R.bound
    have := Nat.choose_le_choose 2 hd
    have := Nat.choose_le_choose 3 hd
    unfold base at *
    omega
  right
  by_cases ht : ∃ A ∈ R.gens, A.card = 3
  · obtain ⟨A,ha,h3⟩ := ht
    right
    exact ⟨R.sys (by omega) (R.d9 ha h3), show R.U.card = k+(R.U.card-k) from by omega,
      (Nat.add_le_add_right hc _).trans R.bound⟩
  · exact Or.inl (hc.trans (R.noTriple ht))




namespace Incidence

variable {S : Sys} {A B P L V Q Y : Finset ℕ} {x y z t : ℕ}

/-- All subsets of a fixed small set up to the indicated size. -/
def layer (A : Finset ℕ) (k : ℕ) :=
  (range (k+1)).biUnion fun i => A.powersetCard i

theorem layer_card (A : Finset ℕ) (k : ℕ) :
    (layer A k).card = ∑ i ∈ range (k+1), A.card.choose i := by
  unfold layer
  rw [card_biUnion]
  · simp only [card_powersetCard]
  · apply Finset.pairwiseDisjoint_iff.mpr
    rintro i _ j _ ⟨R,h⟩
    exact (mem_powersetCard.mp (mem_inter.mp h).1).2.symm.trans
      (mem_powersetCard.mp (mem_inter.mp h).2).2

theorem layer_mem {k : ℕ} :
    B ∈ layer A k ↔ B ⊆ A ∧ B.card ≤ k := by
  constructor
  · intro h
    obtain ⟨i,hi,hb⟩ := mem_biUnion.mp h
    obtain ⟨ss,rfl⟩ := mem_powersetCard.mp hb
    exact ⟨ss,Nat.le_of_lt_succ (mem_range.mp hi)⟩
  · exact fun ⟨h,l⟩ => mem_biUnion.mpr
      ⟨B.card,mem_range.mpr (Nat.lt_succ_of_le l),mem_powersetCard.mpr ⟨h,rfl⟩⟩

theorem closure_sub {k : ℕ} (hk : k ≤ L.card)
    (h : ∀ T ∈ L.powersetCard k, T ∈ S.D ∧ S.cl T ⊆ A) :
    layer L k ⊆ S.D.filter (fun T => S.cl T ⊆ A) := by
  intro B hb
  obtain ⟨ss,l⟩ := layer_mem.mp hb
  obtain ⟨T,bt,tl,ct⟩ := Finset.exists_subsuperset_card_eq ss l hk
  obtain ⟨td,ca⟩ := h T (mem_powersetCard.mpr ⟨tl,ct⟩)
  exact mem_filter.mpr ⟨S.lower bt td,(S.mono (bt.trans (S.self td)) td).trans ca⟩

theorem no_four (hL : L.card = 4) (hA : A ∈ S.G ∨ A.card ≤ S.d)
    (h : ∀ T ∈ L.powersetCard 3, T ∈ S.D ∧ S.cl T ⊆ A) : False := by
  have hh := (card_le_card (closure_sub (by omega) h)).trans (S.capD _ hA)
  rw [layer_card,hL] at hh
  exact (by decide : ¬ ∑ i ∈ range (3+1), Nat.choose 4 i ≤ 14) hh

theorem extensions_pair (hY : Y ⊆ S.U) (hd : Disjoint V Y)
    (hdeg : ∀ x ∈ V, S.d - 4 ≤ (S.partners Y x).card) (hp : P ⊆ V)
    (hle : (S.extensions P).card ≤ S.d - 4) (hx : x ∈ P) :
    S.extensions P = S.partners Y x := by
  have h : S.partners Y x ⊆ S.extensions P := by
    intro t ht
    obtain ⟨ty,tbad⟩ := mem_filter.mp ht
    have tp : t ∉ P := fun h => disjoint_left.mp hd (hp h) ty
    apply mem_filter.mpr
    refine ⟨hY ty,tp,fun hh => tbad (S.lower ?_ hh)⟩
    exact insert_subset (mem_insert_of_mem hx) (singleton_subset_iff.mpr (mem_insert_self _ _))
  exact (eq_of_subset_of_card_le h (hle.trans (hdeg _ (hp hx)))).symm

theorem common (hY : Y ⊆ S.U) (hd : Disjoint V Y)
    (hdeg : ∀ x ∈ V, S.d - 4 ≤ (S.partners Y x).card)
    (hL : L ∈ V.powersetCard 4)
    (hl : ∀ P ∈ L.powersetCard 2, (S.extensions P).card ≤ S.d - 4) :
    ∃ Q ⊆ Y, Q.card ≤ S.d - 4 ∧
      ∀ P ∈ L.powersetCard 2, S.extensions P = Q := by
  obtain ⟨lv,lc⟩ := mem_powersetCard.mp hL
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < L.card by omega)
  have he (P : Finset ℕ) (hp : P ∈ L.powersetCard 2) (z : ℕ) (hz : z ∈ P) :
      S.extensions P = S.partners Y z :=
    extensions_pair hY hd hdeg ((mem_powersetCard.mp hp).1.trans lv) (hl P hp) hz
  refine ⟨S.partners Y x,filter_subset _ _,?_,?_⟩
  · obtain ⟨P,xp,pl,pc⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hx)
      (show ({x} : Finset ℕ).card ≤ 2 by simp) (by omega)
    have ph := mem_powersetCard.mpr ⟨pl,pc⟩
    rw [← he P ph x (singleton_subset_iff.mp xp)]
    exact hl P ph
  · intro P hp
    obtain ⟨pl,pc⟩ := mem_powersetCard.mp hp
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
    rw [he P hp y hy]
    by_cases h : y = x
    · rw [h]
    have xy : ({y,x} : Finset ℕ) ∈ L.powersetCard 2 :=
      mem_powersetCard.mpr ⟨insert_subset (pl hy) (singleton_subset_iff.mpr hx),card_pair h⟩
    exact (he _ xy y (by simp)).symm.trans (he _ xy x (by simp))

theorem inserted_mem (he : ∀ P ∈ L.powersetCard 2, S.extensions P = Q)
    (ht : t ∈ S.U) (hq : t ∉ Q)
    (hB : B ⊆ insert t L) (hc : B.card = 3) (hb : t ∈ B) : B ∈ S.D := by
  have hs : B.erase t ⊆ L := by
    intro u hu
    obtain ⟨ne,bu⟩ := mem_erase.mp hu
    exact (mem_insert.mp (hB bu)).resolve_left ne
  have hp : B.erase t ∈ L.powersetCard 2 :=
    mem_powersetCard.mpr ⟨hs,by have := card_erase_add_one hb; omega⟩
  by_contra h
  apply hq
  rw [← he _ hp]
  exact mem_filter.mpr ⟨ht,notMem_erase _ _,by rwa [insert_erase hb]⟩

theorem triple_mem (hL : L ⊆ S.U) (hd : Disjoint L Q)
    (he : ∀ P ∈ L.powersetCard 2, S.extensions P = Q)
    (hB : B ∈ L.powersetCard 3) : B ∈ S.D := by
  obtain ⟨bl,bc⟩ := mem_powersetCard.mp hB
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < B.card by omega)
  exact inserted_mem he (hL (bl ht)) (disjoint_left.mp hd (bl ht))
    (bl.trans (subset_insert _ _)) bc ht

theorem triple_close (hL : L ⊆ S.U) (hd : Disjoint L Q)
    (he : ∀ P ∈ L.powersetCard 2, S.extensions P = Q)
    (hB : B ∈ L.powersetCard 3) : S.cl B ⊆ L ∪ Q := by
  have hb := triple_mem hL hd he hB
  intro t ht
  by_contra h
  have tl : t ∉ L := fun hh => h (mem_union_left _ hh)
  have tq : t ∉ Q := fun hh => h (mem_union_right _ hh)
  obtain ⟨bl,bc⟩ := mem_powersetCard.mp hB
  have tc : (insert t B).card = 4 := by rw [card_insert_of_notMem (mt (@bl t) tl),bc]
  have ss : insert t B ⊆ S.cl B := insert_subset ht (S.self hb)
  apply no_four tc (Or.inl (S.close hb))
  intro R hr
  obtain ⟨rs,rc⟩ := mem_powersetCard.mp hr
  refine ⟨?_, S.mono (rs.trans ss) hb⟩
  by_cases tr : t ∈ R
  · exact inserted_mem he (S.cover hb ht) tq (rs.trans (insert_subset_insert t bl)) rc tr
  · have rb : R ⊆ B := fun v hv =>
      (mem_insert.mp (rs hv)).resolve_left (fun eq => tr (eq ▸ hv))
    exact S.lower rb hb

end Incidence

theorem fourLt : FourLemma := by
  intro S V Y hv hy hd deg L hl
  by_contra! neg
  obtain ⟨Q,hq,qc,he⟩ := Incidence.common hy hd deg hl neg
  obtain ⟨lv,lc⟩ := mem_powersetCard.mp hl
  have hL := lv.trans hv
  have hD := hd.mono lv hq
  apply Incidence.no_four (S := S) (A := L ∪ Q) lc (Or.inr ?_)
  · exact fun _ h => ⟨Incidence.triple_mem hL hD he h, Incidence.triple_close hL hD he h⟩
  · have := S.d4
    have := card_union_le L Q
    omega

namespace Incidence

variable {S : Sys} {L Q T P : Finset ℕ} {x y z w t u : ℕ}

def extra (S : Sys) (T : Finset ℕ) (t : ℕ) :=
  S.D.filter fun A => 2 ≤ A.card ∧ t ∈ A ∧ A ⊆ insert t T

/-- Pairs joining a label to the triple give separate generators. -/
theorem extra_pairs (ht : t ∉ T) (hp : P ⊆ T)
    (h : ∀ x ∈ P, ({t,x} : Finset ℕ) ∈ S.D) :
    (P.image fun x => ({t,x} : Finset ℕ)) ⊆ extra S T t := by
  intro A ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  have tx : t ≠ x := fun e => ht (e ▸ hp hx)
  exact mem_filter.mpr ⟨h x hx,(card_pair tx).ge,by simp,
    insert_subset_insert _ (singleton_subset_iff.mpr (hp hx))⟩

theorem pair_image (t : ℕ) (P : Finset ℕ) :
    (P.image fun x => ({t,x} : Finset ℕ)).card = P.card := by
  apply card_image_of_injective
  intro x y he
  change ({t,x} : Finset ℕ) = {t,y} at he
  have xy : x = t ∨ x = y := mem_insert.mp (show x ∈ ({t,y} : Finset ℕ)
    by rw [← he]; simp) |>.imp_right mem_singleton.mp
  have yx : y = t ∨ y = x := mem_insert.mp (show y ∈ ({t,x} : Finset ℕ)
    by rw [he]; simp) |>.imp_right mem_singleton.mp
  grind

theorem extra_three (ok : LocalOK S L Q)
    (hT : T ∈ L.powersetCard 3) (ht : t ∈ S.cl T) (hl : t ∉ L) (hq : t ∉ Q) :
    3 ≤ (extra S T t).card := by
  obtain ⟨tl,tc⟩ := mem_powersetCard.mp hT
  have nt : t ∉ T := fun h => hl (tl h)
  by_cases all : ∀ x ∈ T, ({t,x} : Finset ℕ) ∈ S.D
  · have hc := card_le_card (extra_pairs nt (Subset.refl T) all)
    rwa [pair_image,tc] at hc
  push Not at all
  obtain ⟨b,hb,bd⟩ := all
  let P := T.erase b
  have ps : P ⊆ T := erase_subset _ _
  have pc : P.card = 2 := by
    have hh : P.card + 1 = T.card := card_erase_add_one hb
    omega
  have np : t ∉ P := fun h => nt (ps h)
  have th : insert t P ∈ S.D := by
    by_contra h
    refine bd (ok.2 P (mem_powersetCard.mpr ⟨ps.trans tl,pc⟩) t ?_ hq b
      (tl hb) (notMem_erase _ _))
    exact mem_filter.mpr ⟨S.cover (ok.1 T hT) ht,np,h⟩
  have pairs := extra_pairs (S := S) nt ps (fun x hx =>
    S.lower (insert_subset_insert _ (singleton_subset_iff.mpr hx)) th)
  have c : (insert t P).card = 3 := by rw [card_insert_of_notMem np,pc]
  have te : insert t P ∈ extra S T t :=
    mem_filter.mpr ⟨th,by omega,mem_insert_self _ _,insert_subset_insert _ ps⟩
  have ni : insert t P ∉ (P.image fun x => ({t,x} : Finset ℕ)) := by
    intro h
    obtain ⟨x,hx,eq⟩ := mem_image.mp h
    have tx : t ≠ x := fun e => np (e ▸ hx)
    rw [← eq,card_pair tx] at c
    contradiction
  have hc := card_le_card (insert_subset te pairs)
  rwa [card_insert_of_notMem ni,pair_image,pc] at hc

def inner (T : Finset ℕ) := insert T (T.powersetCard 2)

theorem inner_size (hT : T.card = 3) : (inner T).card = 4 := by
  have ne : T ∉ T.powersetCard 2 := by simp [mem_powersetCard,hT]
  rw [inner,card_insert_of_notMem ne,card_powersetCard,hT]
  decide

theorem inner_mem (h : P ∈ inner T) (ht : T.card = 3) : P ⊆ T ∧ 2 ≤ P.card := by
  rcases mem_insert.mp h with rfl|h
  · exact ⟨Subset.refl _,by omega⟩
  obtain ⟨s,c⟩ := mem_powersetCard.mp h
  exact ⟨s,c.ge⟩

theorem extra_bound (hd : T ∈ S.D) (ht : t ∈ S.cl T) :
    extra S T t ⊆ (S.D.filter fun B => 2 ≤ B.card ∧ B ⊆ S.cl T) := by
  intro P hp
  obtain ⟨da,ca,_,ps⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨da,ca,ps.trans (insert_subset ht (S.self hd))⟩

theorem extra_away (hT : T.card = 3) (ht : t ∉ T) :
    Disjoint (inner T) (extra S T t) := by
  refine disjoint_left.mpr fun P hp he => ?_
  exact ht ((inner_mem hp hT).1 (mem_filter.mp he).2.2.1)

theorem tag_unique (ok : LocalOK S L Q)
    (hT : T ∈ L.powersetCard 3)
    (ht : t ∈ S.cl T) (hl : t ∉ L) (hq : t ∉ Q)
    (hu : u ∈ S.cl T) (ul : u ∉ L) (uq : u ∉ Q) : t = u := by
  by_contra ne
  have hd := ok.1 T hT
  obtain ⟨tl,tc⟩ := mem_powersetCard.mp hT
  have nt : t ∉ T := mt (@tl t) hl
  have nu : u ∉ T := mt (@tl u) ul
  have dis : Disjoint (extra S T t) (extra S T u) := by
    refine disjoint_left.mpr fun P hp he => ?_
    have tp : t ∈ P := (mem_filter.mp hp).2.2.1
    have ps : P ⊆ insert u T := (mem_filter.mp he).2.2.2
    exact nt ((mem_insert.mp (ps tp)).resolve_left ne)
  have hi : inner T ⊆ (S.D.filter fun B => 2 ≤ B.card ∧ B ⊆ S.cl T) := by
    intro P hp
    obtain ⟨ps,pc⟩ := inner_mem hp tc
    exact mem_filter.mpr ⟨S.lower ps hd,pc,ps.trans (S.self hd)⟩
  have lim := (card_le_card (union_subset hi
    (union_subset (extra_bound hd ht) (extra_bound hd hu)))).trans (S.residual T hd)
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨extra_away tc nt,extra_away tc nu⟩),
    inner_size tc,card_union_of_disjoint dis] at lim
  have t3 := extra_three ok hT ht hl hq
  have u3 := extra_three ok hT hu ul uq
  have := S.d4
  omega

theorem pair_good (ok : LocalOK S L Q) (lc : 3 ≤ L.card)
    (hp : P ∈ L.powersetCard 2) : P ∈ S.D := by
  obtain ⟨pl,pc⟩ := mem_powersetCard.mp hp
  obtain ⟨T,pt,tl,tc⟩ := exists_subsuperset_card_eq pl (by omega : P.card ≤ 3) lc
  exact S.lower pt (ok.1 _ (mem_powersetCard.mpr ⟨tl,tc⟩))

theorem missing_cl (hd : P ∈ S.D) (ht : t ∈ S.cl P) (tp : t ∉ P) :
    t ∈ S.extensions P := by
  refine mem_filter.mpr ⟨S.cover hd ht,tp,fun td => ?_⟩
  have h1 := S.mono (insert_subset ht (S.self hd)) hd
  have h2 := S.mono ((subset_insert _ _).trans (S.self td)) td
  have e : insert t P = P := S.inj td hd (Subset.antisymm h1 h2)
  exact tp (e ▸ mem_insert_self t P : t ∈ P)

theorem outside (ok : LocalOK S L Q) (hp : P ∈ L.powersetCard 2)
    (ht : t ∈ S.extensions P) : t ∉ L := by
  intro tl
  obtain ⟨pl,pc⟩ := mem_powersetCard.mp hp
  obtain ⟨_,np,miss⟩ := mem_filter.mp ht
  exact miss (ok.1 _ (mem_powersetCard.mpr
    ⟨insert_subset tl pl,by rw [card_insert_of_notMem np,pc]⟩))

def Bad (S : Sys) (Q P : Finset ℕ) : Prop := ¬ S.cl P ⊆ P ∪ Q

theorem triangle_label (ok : LocalOK S L Q)
    (hT : T ∈ L.powersetCard 3) (bad : ∀ P ∈ T.powersetCard 2, Bad S Q P) :
    ∃ t, t ∉ L ∧ t ∉ Q ∧ ∀ P ∈ T.powersetCard 2, t ∈ S.cl P := by
  obtain ⟨tl,tc⟩ := mem_powersetCard.mp hT
  have hd := ok.1 T hT
  have lab (P : Finset ℕ) (hp : P ∈ T.powersetCard 2) :
      ∃ t, t ∉ L ∧ t ∉ Q ∧ t ∈ S.cl P ∧ t ∈ S.cl T := by
    obtain ⟨t,ht,hne⟩ := not_subset.mp (bad P hp)
    have pt := (mem_powersetCard.mp hp).1
    have nt : t ∉ P := fun tp => hne (mem_union_left _ tp)
    exact ⟨t,outside ok (powersetCard_mono tl hp) (missing_cl (S.lower pt hd) ht nt),
      fun tq => hne (mem_union_right _ tq),ht,S.mono (pt.trans (S.self hd)) hd ht⟩
  obtain ⟨P,_,pt,pc⟩ := exists_subsuperset_card_eq (empty_subset T)
    (by simp : (∅ : Finset ℕ).card ≤ 2) (by omega)
  obtain ⟨t,hl,hq,_,ht⟩ := lab P (mem_powersetCard.mpr ⟨pt,pc⟩)
  refine ⟨t,hl,hq,?_⟩
  intro R hr
  obtain ⟨u,ul,uq,uc,ut⟩ := lab R hr
  rw [tag_unique ok hT ht hl hq ut ul uq]
  exact uc

theorem label_pairs (ok : LocalOK S L Q)
    (hT : T ∈ L.powersetCard 3) (hl : t ∉ L) (hq : t ∉ Q)
    (lab : ∀ P ∈ T.powersetCard 2, t ∈ S.cl P) :
    ∀ x ∈ T, ({t,x} : Finset ℕ) ∈ S.D := by
  intro x hx
  obtain ⟨tl,tc⟩ := mem_powersetCard.mp hT
  have hp : T.erase x ∈ T.powersetCard 2 :=
    mem_powersetCard.mpr ⟨erase_subset _ _,by have := card_erase_add_one hx; omega⟩
  have td := S.lower (erase_subset x T) (ok.1 T hT)
  have et := missing_cl td (lab _ hp) (fun h => hl (tl (erase_subset _ _ h)))
  exact ok.2 _ (powersetCard_mono tl hp) t et hq x (tl hx) (notMem_erase _ _)

/-- In a four-set containing a labeled triangle every outside label is the same. -/
theorem all_pairs_close {A : Finset ℕ} (ok : LocalOK S L Q)
    (ta : T ⊆ A) (al : A ⊆ L) (ac : A.card = 4) (tc : T.card = 3)
    (hl : t ∉ L) (hq : t ∉ Q) (lab : ∀ P ∈ T.powersetCard 2, t ∈ S.cl P) :
    ∀ P ∈ A.powersetCard 2, P ∈ S.D ∧ S.cl P ⊆ insert t (A ∪ Q) := by
  intro P hp
  obtain ⟨pa,pc⟩ := mem_powersetCard.mp hp
  obtain ⟨R,pr,ra,rc⟩ := exists_subsuperset_card_eq pa (by omega : P.card ≤ 3) (by omega)
  have rt : 2 ≤ (T ∩ R).card := by
    have := card_le_card (union_subset ta ra)
    have := card_union_add_card_inter T R
    omega
  obtain ⟨B,_,bs,bc⟩ := exists_subsuperset_card_eq (empty_subset (T ∩ R))
    (by simp : (∅ : Finset ℕ).card ≤ 2) rt
  have hR : R ∈ L.powersetCard 3 := mem_powersetCard.mpr ⟨ra.trans al,rc⟩
  have rd := ok.1 R hR
  have br : B ⊆ R := bs.trans inter_subset_right
  have pt := S.lower pr rd
  have labt : t ∈ S.cl R := S.mono (br.trans (S.self rd)) rd
    (lab B (mem_powersetCard.mpr ⟨bs.trans inter_subset_left,bc⟩))
  refine ⟨pt,?_⟩
  intro u hu
  by_cases un : u ∈ A ∪ Q
  · exact mem_insert_of_mem un
  have np : u ∉ P := fun h => un (mem_union_left _ (pa h))
  have ul := outside ok (powersetCard_mono al hp) (missing_cl pt hu np)
  have uq : u ∉ Q := fun h => un (mem_union_right _ h)
  have ur : u ∈ S.cl R := S.mono (pr.trans (S.self rd)) rd hu
  exact mem_insert.mpr (Or.inl (tag_unique ok hR ur ul uq labt hl hq))

theorem additional {A B : Finset ℕ} (hT : T.card = 3) (ta : T ⊆ A)
    (lab : ∀ P ∈ T.powersetCard 2, t ∈ S.cl P)
    (h : ∀ P ∈ A.powersetCard 2, P ∈ S.D ∧ S.cl P ⊆ B)
    (hp : ∀ x ∈ T, ({t,x} : Finset ℕ) ∈ S.D) :
    insert {t} (T.image fun x => ({t,x} : Finset ℕ)) ⊆ S.D.filter (fun R => S.cl R ⊆ B) := by
  have pair (x : ℕ) (hx : x ∈ T) : S.cl {t,x} ⊆ B := by
    obtain ⟨P,xp,pt,pc⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hx)
      (show ({x} : Finset ℕ).card ≤ 2 by simp) (by omega)
    obtain ⟨pd,pc'⟩ := h _ (mem_powersetCard.mpr ⟨pt.trans ta,pc⟩)
    have ts := lab P (mem_powersetCard.mpr ⟨pt,pc⟩)
    exact (S.mono (insert_subset ts (xp.trans (S.self pd))) pd).trans pc'
  intro R hr
  rcases mem_insert.mp hr with rfl|hi
  · obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    have ss : ({t} : Finset ℕ) ⊆ {t,x} := by simp
    exact mem_filter.mpr ⟨S.lower ss (hp _ hx),
      (S.mono (ss.trans (S.self (hp _ hx))) (hp _ hx)).trans (pair _ hx)⟩
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨hp x hx,pair x hx⟩

theorem no_triangle (ok : LocalOK S L Q) (hc : 4 ≤ L.card)
    (q : Q.card < S.d - 4) (hT : T ∈ L.powersetCard 3)
    (bad : ∀ P ∈ T.powersetCard 2, Bad S Q P) : False := by
  obtain ⟨t,hl,hq,lab⟩ := triangle_label ok hT bad
  obtain ⟨tl,tc⟩ := mem_powersetCard.mp hT
  obtain ⟨A,ta,al,ac⟩ := exists_subsuperset_card_eq tl (by omega) hc
  have nt : t ∉ A := mt (@al t) hl
  let B := insert t (A ∪ Q)
  have bc : B.card ≤ S.d := by
    have i := card_insert_le t (A ∪ Q)
    have u := card_union_le A Q
    unfold B
    omega
  have all := all_pairs_close ok ta al ac tc hl hq lab
  have basic := closure_sub (by omega : 2 ≤ A.card) all
  have add := additional tc ta lab all (label_pairs ok hT hl hq lab)
  have dis : Disjoint (layer A 2) (insert {t} (T.image fun x => ({t,x} : Finset ℕ))) := by
    refine disjoint_left.mpr fun R hr ht => ?_
    apply nt
    apply (layer_mem.mp hr).1
    rcases mem_insert.mp ht with rfl|ht
    · exact mem_singleton_self t
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact mem_insert_self _ _
  have single : ({t} : Finset ℕ) ∉ T.image (fun x => ({t,x} : Finset ℕ)) := by
    intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    have ne : t ≠ x := fun e => nt (e ▸ ta hx)
    have ce := congrArg Finset.card he
    rw [card_pair ne,card_singleton] at ce
    contradiction
  have lim := (card_le_card (union_subset basic add)).trans (S.capD B (Or.inr bc))
  rw [card_union_of_disjoint dis,layer_card,ac,card_insert_of_notMem single,pair_image,tc] at lim
  exact (by decide : ¬ (∑ i ∈ range (2+1), Nat.choose 4 i) + (3+1) ≤ 14) lim

/-- The elementary Ramsey bound needed for the finite selection step. -/
theorem independent (S : Sys) (L Q : Finset ℕ)
    (free : ∀ T ∈ L.powersetCard 3, (∀ P ∈ T.powersetCard 2, Bad S Q P) → False)
    (k : ℕ) (hk : k ≤ 5) (A : Finset ℕ) (ha : A ⊆ L) (ca : 5*k ≤ A.card) :
    ∃ I ⊆ A, I.card = k ∧ ∀ P ∈ I.powersetCard 2, S.cl P ⊆ P ∪ Q := by
  classical
  induction k generalizing A with
  | zero =>
    refine ⟨∅,empty_subset _,card_empty,?_⟩
    intro P hp
    obtain ⟨s,c⟩ := mem_powersetCard.mp hp
    rw [subset_empty.mp s,card_empty] at c
    contradiction
  | succ k ih =>
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    let N := A.filter fun y => x ≠ y ∧ Bad S Q {x,y}
    have na : N ⊆ A := filter_subset _ _
    by_cases big : k+1 ≤ N.card
    · obtain ⟨I,_,is,ic⟩ := exists_subsuperset_card_eq (empty_subset N) (by simp) big
      refine ⟨I,is.trans na,ic,?_⟩
      intro P hp
      obtain ⟨pn,pc⟩ := mem_powersetCard.mp (powersetCard_mono is hp)
      obtain ⟨y,z,yz,rfl⟩ := card_eq_two.mp pc
      obtain ⟨ya,xy,by'⟩ := mem_filter.mp (pn (mem_insert_self _ _))
      obtain ⟨za,xz,bz⟩ := mem_filter.mp (pn (by simp : z ∈ ({y,z} : Finset ℕ)))
      have tr : ({x,y,z} : Finset ℕ) ∈ L.powersetCard 3 := by
        refine mem_powersetCard.mpr ⟨insert_subset (ha hx) ((pn.trans na).trans ha),?_⟩
        rw [card_insert_of_notMem (by simp [xy,xz] : x ∉ ({y,z} : Finset ℕ)),card_pair yz]
      by_contra h
      apply free _ tr
      intro R hr
      obtain ⟨rs,rc⟩ := mem_powersetCard.mp hr
      obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp rc
      have r : ({a,b} : Finset ℕ) = {x,y} ∨ ({a,b} : Finset ℕ) = {x,z} ∨
          ({a,b} : Finset ℕ) = {y,z} := by
        have ai : a ∈ ({x,y,z} : Finset ℕ) := rs (by simp)
        have bi : b ∈ ({x,y,z} : Finset ℕ) := rs (by simp)
        simp only [mem_insert,mem_singleton] at ai bi
        rcases ai with rfl|rfl|rfl <;> rcases bi with rfl|rfl|rfl <;>
          first | contradiction | simp [Finset.pair_comm]
      rcases r with e|e|e
      · rw [e]; exact by'
      · rw [e]; exact bz
      · rw [e]; exact h
    · let B := (A.erase x) \ N
      have ba : B ⊆ A := sdiff_subset.trans (erase_subset _ _)
      have size : 5*k ≤ B.card := by
        have hi := card_erase_add_one hx
        have ns : N ⊆ A.erase x := by
          intro y hy
          obtain ⟨ay,xy,_⟩ := mem_filter.mp hy
          exact mem_erase.mpr ⟨Ne.symm xy,ay⟩
        have eq : B.card + N.card = (A.erase x).card := card_sdiff_add_card_eq_card ns
        omega
      obtain ⟨I,ib,ic,good⟩ := ih (by omega) B (ba.trans ha) size
      have sub : I ⊆ A.erase x := ib.trans sdiff_subset
      have nx : x ∉ I := fun h => notMem_erase _ _ (sub h)
      refine ⟨insert x I,insert_subset hx (ib.trans ba),by rw [card_insert_of_notMem nx,ic],?_⟩
      intro P hp
      obtain ⟨ps,pc⟩ := mem_powersetCard.mp hp
      by_cases xp : x ∈ P
      · have ec : (P.erase x).card = 1 := by have := card_erase_add_one xp; omega
        obtain ⟨y,ey⟩ := card_eq_one.mp ec
        have xy : x ≠ y := by
          have hh := notMem_erase x P
          rw [ey,mem_singleton] at hh
          exact hh
        have ne : P = {x,y} := by rw [← ey,insert_erase xp]
        have yi : y ∈ I := (mem_insert.mp (ps (by rw [ne];simp))).resolve_left (Ne.symm xy)
        have yn : y ∉ N := (mem_sdiff.mp (ib yi)).2
        rw [ne]
        by_contra hh
        exact yn (mem_filter.mpr ⟨ba (ib yi),xy,hh⟩)
      · have pi : P ⊆ I := fun y hy => (mem_insert.mp (ps hy)).resolve_left (fun e => xp (e ▸ hy))
        exact good P (mem_powersetCard.mpr ⟨pi,pc⟩)

end Incidence

theorem localLt : LocalLemma := by
  intro S L Q _ hc q ok
  obtain ⟨I,il,ic,free⟩ := Incidence.independent S L Q
    (fun _ h => Incidence.no_triangle ok (by omega) q h) 5 (by decide) L (Subset.refl _) hc
  have ci : (I ∪ Q).card ≤ S.d := by
    have := card_union_le I Q
    omega
  have cs : Incidence.layer I 2 ⊆ S.D.filter (fun R => S.cl R ⊆ I ∪ Q) := by
    apply Incidence.closure_sub (by omega)
    intro P hp
    exact ⟨Incidence.pair_good ok (by omega) (powersetCard_mono il hp),
      (free _ hp).trans (union_subset_union (mem_powersetCard.mp hp).1 (Subset.refl _))⟩
  have lim := (card_le_card cs).trans (S.capD _ (Or.inr ci))
  rw [Incidence.layer_card,ic] at lim
  exact (by decide : ¬ (∑ i ∈ range (2+1), Nat.choose 5 i) ≤ 14) lim


namespace PairCount

lemma ext_inj (P : Finset ℕ) {z t : ℕ} (hz : z ∉ P) (_ht : t ∉ P)
    (he : insert z P = insert t P) : z = t := by
  have h : z ∈ insert t P := he ▸ mem_insert_self z P
  exact (mem_insert.mp h).resolve_right hz

lemma covered {S : Sys} {W P : Finset ℕ} (hw : W ⊆ S.U) (hp : P ∈ W.powersetCard 2)
    {x : ℕ} (hx : x ∈ S.extensions P) : insert x P ∈ S.miss := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hp
  obtain ⟨hu,hx',hn⟩ := mem_filter.mp hx
  exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hu (hs.trans hw), by
    rw [card_insert_of_notMem hx',hc]⟩,hn⟩

lemma ext_le {S : Sys} {W P : Finset ℕ} (hw : W ⊆ S.U) (hp : P ∈ W.powersetCard 2) :
    (S.extensions P).card ≤ (S.miss.filter (P ⊆ ·)).card := by
  refine card_le_card_of_injOn (fun z => insert z P) ?_ ?_
  · intro z hz
    exact mem_filter.mpr ⟨covered hw hp hz,subset_insert _ _⟩
  · intro z hz t ht he
    exact ext_inj P (mem_filter.mp hz).2.1 (mem_filter.mp ht).2.1 he

lemma below (W T : Finset ℕ) :
    ((W.powersetCard 2).filter (· ⊆ T)).card ≤ (W ∩ T).card.choose 2 := by
  have hs : (W.powersetCard 2).filter (· ⊆ T) ⊆ (W ∩ T).powersetCard 2 := by
    intro P hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    obtain ⟨hc,he⟩ := mem_powersetCard.mp ha
    exact mem_powersetCard.mpr ⟨subset_inter hc hb,he⟩
  simpa only [card_powersetCard] using card_le_card hs

lemma below_three (S : Sys) (W : Finset ℕ) {T : Finset ℕ} (ht : T ∈ S.miss) :
    ((W.powersetCard 2).filter (· ⊆ T)).card ≤ 3 := by
  have h3 := (mem_powersetCard.mp (mem_sdiff.mp ht).1).2
  have hle : (W ∩ T).card ≤ 3 := (card_le_card inter_subset_right).trans_eq h3
  exact (below W T).trans ((Nat.choose_le_choose 2 hle).trans (by decide))

end PairCount

lemma sum_extensions (S : Sys) (W : Finset ℕ) (hw : W ⊆ S.U) :
    (∑ P ∈ W.powersetCard 2, (S.extensions P).card) ≤ 3*S.miss.card := by
  calc
    _ ≤ ∑ P ∈ W.powersetCard 2, (S.miss.filter (P ⊆ ·)).card :=
      sum_le_sum fun _ hp => PairCount.ext_le hw hp
    _ = ∑ T ∈ S.miss, ((W.powersetCard 2).filter (· ⊆ T)).card :=
      by
        simp_rw [card_eq_sum_ones,sum_filter]
        exact sum_comm
    _ ≤ ∑ _T ∈ S.miss, 3 := sum_le_sum fun _ ht => PairCount.below_three S W ht
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]


namespace PairCount

variable {S : Sys} {P T V Y : Finset ℕ}

lemma rich (hf : FourLemma) (hv : V ⊆ S.U) (hy : Y ⊆ S.U) (hd : Disjoint V Y)
    (hm : ∀ x ∈ V, S.d - 4 ≤ (S.partners Y x).card) (h4 : 4 ≤ V.card) :
    V.card.choose 2 ≤ 6 * ((V.powersetCard 2).filter
      (fun P => S.d - 4 < (S.extensions P).card)).card := by
  let A := (V.powersetCard 2).filter (fun P => S.d - 4 < (S.extensions P).card)
  have h : (V.powersetCard 4).card * 1 ≤ A.card * (V.card - 2).choose 2 := by
    refine card_mul_le_card_mul (fun L P => P ⊆ L) ?_ ?_
    · intro L hL
      obtain ⟨P,hP,hg⟩ := hf S V Y hv hy hd hm L hL
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hP
      have hh : P ⊆ V := hs.trans (mem_powersetCard.mp hL).1
      exact card_pos.mpr ⟨P,mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hh,hc⟩,hg⟩,hs⟩⟩
    · intro P hP
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp (mem_filter.mp hP).1
      unfold bipartiteBelow
      rw [card_filter_powersetCard_subset _ _ _ hs (by omega),hc]
  rw [card_powersetCard,mul_one] at h
  have he : V.card.choose 4 * 6 = V.card.choose 2 * (V.card - 2).choose 2 :=
    Nat.choose_mul (k:=4) (s:=2) (by decide)
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (by omega : 2 ≤ V.card - 2))
  rw [← he,mul_assoc]
  exact (Nat.mul_le_mul_right 6 h).trans_eq (by rw [mul_comm])

lemma incidence (ht : T ∈ S.miss) :
    (((V.powersetCard 2).filter (· ⊆ T)).card *
      (1 + if ¬ T ⊆ V then 2 else 0)) ≤ 3 := by
  have h3 := (mem_powersetCard.mp (mem_sdiff.mp ht).1).2
  have hc := below V T
  by_cases h : T ⊆ V
  · rw [if_neg (not_not.mpr h),add_zero,mul_one]
    have hle : (V ∩ T).card ≤ 3 := (card_le_card inter_subset_right).trans_eq h3
    exact hc.trans ((Nat.choose_le_choose 2 hle).trans (by decide))
  · rw [if_pos h]
    have hle : (V ∩ T).card ≤ 2 := by
      by_contra! hh
      have he : V ∩ T = T :=
        eq_of_subset_of_card_le inter_subset_right (by omega)
      exact h (inter_eq_right.mp he)
    have h1 := hc.trans ((Nat.choose_le_choose 2 hle).trans (by decide : Nat.choose 2 2 ≤ 1))
    omega

lemma partners_bound (hv : V ⊆ S.U) (hy : Y ⊆ S.U) (hd : Disjoint V Y)
    (hm : ∀ x ∈ V, S.d - 4 ≤ (S.partners Y x).card) (hp : P ∈ V.powersetCard 2) :
    S.d - 4 ≤ ((S.miss.filter (P ⊆ ·)).filter (fun T => ¬ T ⊆ V)).card := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hp
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < P.card)
  have hn {z : ℕ} (hz : z ∈ S.partners Y x) : z ∉ V :=
    fun h => (disjoint_left.mp hd) h (mem_filter.mp hz).1
  refine (hm x (hs hx)).trans (card_le_card_of_injOn (fun z => insert z P) ?_ ?_)
  · intro z hz
    obtain ⟨hyz,hmz⟩ := mem_filter.mp hz
    have he : z ∈ S.extensions P := by
      refine mem_filter.mpr ⟨hy hyz,fun he => hn hz (hs he),?_⟩
      intro h
      apply hmz
      exact S.lower (insert_subset (mem_insert_of_mem hx)
        (singleton_subset_iff.mpr (mem_insert_self _ _))) h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨covered hv hp he,subset_insert _ _⟩,
      fun h => hn hz (h (mem_insert_self _ _))⟩
  · intro z hz t ht he
    exact ext_inj P (fun h => hn hz (hs h)) (fun h => hn ht (hs h)) he

def weight (V T : Finset ℕ) : ℕ := 1 + if ¬ T ⊆ V then 2 else 0

lemma weight_lower (hv : V ⊆ S.U) (hy : Y ⊆ S.U) (hd : Disjoint V Y)
    (hm : ∀ x ∈ V, S.d - 4 ≤ (S.partners Y x).card) (hp : P ∈ V.powersetCard 2) :
    3*(S.d - 4) + (if S.d - 4 < (S.extensions P).card then 1 else 0) ≤
      ∑ T ∈ S.miss.filter (P ⊆ ·), weight V T := by
  have hc := partners_bound hv hy hd hm hp
  have he := ext_le (S := S) hv hp
  have hl := hc.trans (card_filter_le _ _)
  simp only [weight,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one]
  split <;> omega

lemma weight_total (S : Sys) (V : Finset ℕ) :
    (∑ P ∈ V.powersetCard 2, ∑ T ∈ S.miss.filter (P ⊆ ·), weight V T) ≤ 3*S.miss.card := by
  calc
    _ = ∑ T ∈ S.miss, ∑ _P ∈ (V.powersetCard 2).filter (· ⊆ T), weight V T :=
      by
        simp_rw [sum_filter]
        exact sum_comm
    _ ≤ ∑ _T ∈ S.miss, 3 := by
      refine sum_le_sum fun T ht => ?_
      rw [sum_const,nsmul_eq_mul]
      exact incidence ht
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

lemma count_aux (hf : FourLemma) (hv : V ⊆ S.U) (hy : Y ⊆ S.U) (hd : Disjoint V Y)
    (hm : ∀ x ∈ V, S.d - 4 ≤ (S.partners Y x).card) (h4 : 4 ≤ V.card) :
    (18*(S.d - 4)+1) * V.card.choose 2 ≤ 18*S.miss.card := by
  have hh := rich hf hv hy hd hm h4
  have h := le_trans (sum_le_sum fun P hp => weight_lower hv hy hd hm hp) (weight_total S V)
  rw [sum_add_distrib, ← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    mul_one,card_powersetCard] at h
  nlinarith only [h,hh]

lemma numeric {s m v n : ℕ} (hs : s ≤ 5) (hn : 1000 ≤ n) (hv : 999*n ≤ 1000*v)
    (hc : (18*s+1)*v.choose 2 ≤ 18*m) : (50*s+1)*n^2 ≤ 100*m := by
  have hv' : 998*n ≤ 1000*(v-1) := by omega
  have he : v.choose 2 * 2 = v*(v-1) := by
    simpa using (Nat.choose_mul (n:=v) (s:=1) (k:=2) (by decide))
  have hb : 995*n^2 ≤ 2000*v.choose 2 := by
    nlinarith only [Nat.mul_le_mul hv hv',he, sq_nonneg n]
  have hfactor : 360*(50*s+1) ≤ 995*(18*s+1) := by omega
  nlinarith only [Nat.mul_le_mul_right (n^2) hfactor, Nat.mul_le_mul_left (18*s+1) hb, hc]

end PairCount

theorem countMiss (hf : FourLemma) : CountLemma := by
  refine ⟨1000,?_⟩
  intro S V Y hn hv hy hd hm hsize
  have hd9 := S.d9
  exact PairCount.numeric (by omega) hn hsize
    (PairCount.count_aux hf hv hy hd hm (by omega))

/-! If many vertices have fewer than d−4 frequent partners, we build
an increasing list of frequent partners common to a positive proportion
of those vertices. The local lemma forces each extension by counting
forbidden triples inside every 25-set. -/

namespace Rich

/-- For a missing extension t of a pair P, we forbid P with t itself,
and with any missing neighbor of t unless t is already in Q. -/
def marked (S : Sys) (W Q : Finset ℕ) (t : ℕ) : Finset ℕ :=
  insert t (if t ∈ Q then ∅ else S.partners W t)

def bad (S : Sys) (W Q : Finset ℕ) : Finset (Finset ℕ) :=
  (W.powersetCard 2).biUnion fun P =>
    (S.extensions P).biUnion fun t => (marked S W Q t).image fun b => insert b P

lemma mk_bad {S : Sys} {W Q P : Finset ℕ} {t b : ℕ}
    (hp : P ∈ W.powersetCard 2) (ht : t ∈ S.extensions P)
    (hb : b ∈ marked S W Q t) : insert b P ∈ bad S W Q :=
  mem_biUnion.mpr ⟨P, hp, mem_biUnion.mpr ⟨t, ht, mem_image.mpr ⟨b,hb,rfl⟩⟩⟩

lemma hit (hl : LocalLemma) {S : Sys} {L Q W : Finset ℕ}
    (hw : W ⊆ S.U) (hq : Q.card < S.d - 4) (hL : L ∈ W.powersetCard 25) :
    ∃ T ∈ bad S W Q, T ∈ L.powersetCard 3 := by
  obtain ⟨hlw, hsize⟩ := mem_powersetCard.mp hL
  by_contra! h
  refine hl S L Q (hlw.trans hw) hsize.ge hq ⟨?_, ?_⟩
  · intro T hT
    obtain ⟨htl, htc⟩ := mem_powersetCard.mp hT
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < T.card by omega)
    have hp : T.erase t ∈ W.powersetCard 2 :=
      mem_powersetCard.mpr ⟨(erase_subset t T).trans (htl.trans hlw), by
        rw [card_erase_of_mem ht, htc]⟩
    by_contra hc
    have he : t ∈ S.extensions (T.erase t) := by
      exact mem_filter.mpr ⟨hw (hlw (htl ht)), notMem_erase _ _, by rwa [insert_erase ht]⟩
    have hb : t ∈ marked S W Q t := mem_insert_self _ _
    have hitT := mk_bad hp he hb
    rw [insert_erase ht] at hitT
    exact h T hitT hT
  · intro P hp t ht hq' b hb hbp
    obtain ⟨hpl, hpc⟩ := mem_powersetCard.mp hp
    by_contra hc
    have hm : b ∈ marked S W Q t := by
      unfold marked
      rw [if_neg hq']
      exact mem_insert_of_mem (mem_filter.mpr ⟨hlw hb, hc⟩)
    have hitT := mk_bad (mem_powersetCard.mpr ⟨hpl.trans hlw, hpc⟩) ht hm
    apply h _ hitT
    exact mem_powersetCard.mpr ⟨insert_subset hb hpl, by rw [card_insert_of_notMem hbp, hpc]⟩

/-- Counting each 25-set by one forbidden triple and its complement. -/
lemma triples_lower (w m : ℕ) (hw : 48 ≤ w)
    (h : w.choose 25 ≤ m*w.choose 22) : w^3 ≤ 110400*m := by
  have step (j : ℕ) (hj : j ≤ 24) :
      w*w.choose j ≤ 2*(j+1)*w.choose (j+1) := by
    calc
      _ ≤ (2*(w-j))*w.choose j := Nat.mul_le_mul_right _ (by omega)
      _ = 2*(w.choose j*(w-j)) := by ring
      _ = _ := by rw [← Nat.choose_succ_right_eq]; ring
  have h₁ : w * w.choose 22 ≤ 46 * w.choose 23 := step 22 (by decide)
  have h₂ : w * w.choose 23 ≤ 48 * w.choose 24 := step 23 (by decide)
  have h₃ : w * w.choose 24 ≤ 50 * w.choose 25 := step 24 (by decide)
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show 22 ≤ w by omega))
  linarith only [Nat.mul_le_mul_left (w*w) h₁, Nat.mul_le_mul_left w h₂, h₃, h]

lemma many_bad (hl : LocalLemma) {S : Sys} {Q W : Finset ℕ}
    (hw : W ⊆ S.U) (hq : Q.card < S.d - 4) (hsize : 48 ≤ W.card) :
    W.card^3 ≤ 110400 * (bad S W Q).card := by
  have sub : W.powersetCard 25 ⊆
      (bad S W Q ×ˢ W.powersetCard 22).image (fun p => p.1 ∪ p.2) := by
    intro L hL
    obtain ⟨T,ht,htL⟩ := hit hl hw hq hL
    obtain ⟨hlw,hlc⟩ := mem_powersetCard.mp hL
    obtain ⟨htl,htc⟩ := mem_powersetCard.mp htL
    refine mem_image.mpr ⟨(T,L \ T), mem_product.mpr ⟨ht, ?_⟩, ?_⟩
    · refine mem_powersetCard.mpr ⟨sdiff_subset.trans hlw, ?_⟩
      rw [card_sdiff_of_subset htl, hlc, htc]
    · change T ∪ (L \ T) = L
      exact union_sdiff_of_subset htl
  apply triples_lower _ _ hsize
  simpa only [card_product, card_powersetCard] using (card_le_card sub).trans card_image_le

lemma bad_upper {S : Sys} {Q W : Finset ℕ} {M : ℕ}
    (hw : W ⊆ S.U) (hM : ∀ t ∈ S.U \ Q, (S.partners W t).card ≤ M) :
    (bad S W Q).card ≤ 3*S.miss.card*(M+1) := by
  unfold bad
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ P ∈ W.powersetCard 2, (S.extensions P).card * (M+1) := by
      refine sum_le_sum fun P _ => ?_
      apply card_biUnion_le_card_mul
      intro t ht
      refine card_image_le.trans ?_
      unfold marked
      refine (card_insert_le ..).trans (Nat.add_le_add_right ?_ _)
      split
      · simp
      · exact hM t (mem_sdiff.mpr ⟨(mem_filter.mp ht).1, ‹t ∉ Q›⟩)
    _ ≤ _ := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ (sum_extensions S W hw)

def step (A : ℕ) : ℕ := 2000000*A^3

lemma step_large {A : ℕ} (ha : 1 ≤ A) : 48 * A ≤ step A := by
  have hx : A ≤ A^3 := by
    simpa using Nat.pow_le_pow_right ha (show 1 ≤ 3 by decide)
  unfold step
  omega

/-- A dense set W has a large subset sharing a missing partner outside Q. -/
lemma extract (hl : LocalLemma) (S : Sys) (W Q : Finset ℕ) (A : ℕ)
    (hw : W ⊆ S.U) (hq : Q.card < S.d - 4)
    (ha : 1 ≤ A) (hn : step A ≤ S.U.card) (hd : S.U.card ≤ A*W.card)
    (hm : S.miss.card ≤ 3*S.U.card^2) :
    ∃ t ∈ S.U \ Q, S.U.card ≤ step A * (S.partners W t).card := by
  have hw48 : 48 ≤ W.card := Nat.le_of_mul_le_mul_left
    ((Nat.mul_comm A 48).le.trans ((step_large ha).trans (hn.trans hd))) ha
  have h48 := hw48.trans (card_le_card hw)
  have hne : (S.U \ Q).Nonempty := by
    apply card_pos.mp
    have hd9 := S.d9
    have := card_le_card_sdiff_add_card (s := S.U) (t := Q)
    omega
  obtain ⟨t, ht, htmax⟩ := exists_max_image _ (fun u => (S.partners W u).card) hne
  refine ⟨t, ht, ?_⟩
  let M := (S.partners W t).card
  have lower := many_bad hl hw hq hw48
  have upper : (bad S W Q).card ≤ 3*S.miss.card*(M+1) := bad_upper hw htmax
  have cube : S.U.card^3 ≤ 993600*A^3*(M+1)*S.U.card^2 := by
    calc
      _ ≤ (A*W.card)^3 := Nat.pow_le_pow_left hd _
      _ = A^3*W.card^3 := mul_pow ..
      _ ≤ A^3*(110400*(3*(3*S.U.card^2)*(M+1))) := by
        apply Nat.mul_le_mul_left
        apply lower.trans
        apply Nat.mul_le_mul_left
        exact upper.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm))
      _ = _ := by ring
  have hp : 0 < S.U.card ^ 2 := by
    have : 0 < S.U.card := by omega
    positivity
  rw [show S.U.card^3 = S.U.card * S.U.card^2 by ring] at cube
  have h := Nat.le_of_mul_le_mul_right cube hp
  change S.U.card ≤ step A * M
  unfold step at hn ⊢
  linarith [Nat.zero_le (A^3), Nat.zero_le (A^3*M)]

/-- Missing pairs force every extension to be missing. -/
def pairMiss (S : Sys) := S.U.powersetCard 2 \ S.D

lemma pairs (S : Sys) (hn : 4 ≤ S.U.card) (hm : S.miss.card ≤ 3*S.U.card^2) :
    (pairMiss S).card ≤ 18*S.U.card := by
  have est (P : Finset ℕ) (hp : P ∈ pairMiss S) :
      S.U.card ≤ 2*(S.extensions P).card := by
    obtain ⟨hup, hp'⟩ := mem_sdiff.mp hp
    obtain ⟨hpu, hpc⟩ := mem_powersetCard.mp hup
    have sub : S.U \ P ⊆ S.extensions P := by
      intro x hx
      obtain ⟨hxu,hxp⟩ := mem_sdiff.mp hx
      exact mem_filter.mpr ⟨hxu,hxp,fun h => hp' (S.lower (subset_insert _ _) h)⟩
    have he := card_sdiff_add_card_eq_card hpu
    have h := card_le_card sub
    omega
  have bound : (pairMiss S).card * S.U.card ≤ 18*S.U.card^2 := by
    calc
      _ = ∑ _P ∈ pairMiss S, S.U.card := by simp
      _ ≤ ∑ P ∈ pairMiss S, 2*(S.extensions P).card := sum_le_sum est
      _ ≤ ∑ P ∈ S.U.powersetCard 2, 2*(S.extensions P).card :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; omega)
      _ ≤ _ := by
        rw [← mul_sum]
        linarith only [sum_extensions S S.U (Subset.rfl), hm]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < S.U.card by omega)
  convert bound using 1
  ring

lemma partner_sum (S : Sys) (hn : 4 ≤ S.U.card)
    (hm : S.miss.card ≤ 3*S.U.card^2) :
    (∑ t ∈ S.U, (S.partners S.U t).card) ≤ 36*S.U.card := by
  have localBound (t : ℕ) (ht : t ∈ S.U) :
      (S.partners S.U t).card ≤ ((pairMiss S).filter (fun P => t ∈ P)).card := by
    apply card_le_card_of_injOn (fun x => ({t,x} : Finset ℕ))
    · intro x hx
      obtain ⟨hxu,hx'⟩ := mem_filter.mp hx
      have htx : t ≠ x := by
        intro he
        subst x
        exact hx' (by simpa using S.single ht)
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset ht (singleton_subset_iff.mpr hxu), card_pair htx⟩,hx'⟩, by simp⟩
    · intro x _ y _ h
      change ({t,x} : Finset ℕ) = {t,y} at h
      have hx : x ∈ ({t,y} : Finset ℕ) := by rw [← h]; simp
      have hy : y ∈ ({t,x} : Finset ℕ) := by rw [h]; simp
      simp only [mem_insert, mem_singleton] at hx hy
      grind
  calc
    _ ≤ ∑ t ∈ S.U, ((pairMiss S).filter (fun P => t ∈ P)).card := sum_le_sum localBound
    _ = ∑ P ∈ pairMiss S, (S.U.filter (fun t => t ∈ P)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _P ∈ pairMiss S, 2 := by
      refine sum_le_sum fun P hp => ?_
      have he := (mem_powersetCard.mp (mem_sdiff.mp hp).1).2
      exact (card_le_card (show (S.U.filter fun t => t ∈ P) ⊆ P from
        fun t ht => (mem_filter.mp ht).2)).trans he.le
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul]
      linarith only [pairs S hn hm]

/-- A frequent vertex has at least one missing partner per D vertices. -/
def heavy (S : Sys) (D : ℕ) :=
  S.U.filter fun x => S.U.card ≤ D*(S.partners S.U x).card

lemma heavy_bound (S : Sys) (D : ℕ) (hn : 4 ≤ S.U.card)
    (hm : S.miss.card ≤ 3*S.U.card^2) :
    (heavy S D).card ≤ 36*D := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < S.U.card by omega)
  calc
    _ = ∑ _x ∈ heavy S D, S.U.card := by simp
    _ ≤ ∑ x ∈ heavy S D, D*(S.partners S.U x).card :=
      sum_le_sum fun _ hx => (mem_filter.mp hx).2
    _ ≤ ∑ x ∈ S.U, D*(S.partners S.U x).card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; omega)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (Nat.mul_le_mul_left D (partner_sum S hn hm)).trans (by rw [← mul_assoc, mul_comm D])

def scale : ℕ → ℕ
  | 0 => 2000
  | i+1 => step (scale i)

lemma scale_pos (i : ℕ) : 1 ≤ scale i := by
  induction i with
  | zero => exact (by decide : 1 ≤ 2000)
  | succ i ih =>
    rw [scale]
    exact le_trans (by omega : 1 ≤ 48*scale i) (step_large ih)

lemma scale_mono : Monotone scale := by
  apply monotone_nat_of_le_succ
  intro i
  rw [scale]
  exact le_trans (by omega : scale i ≤ 48*scale i) (step_large (scale_pos i))

def cold (S : Sys) (Y : Finset ℕ) :=
  S.U.filter fun x => (S.partners Y x).card < S.d - 4

lemma cold_bound (hl : LocalLemma) (S : Sys) (D : ℕ)
    (hd : scale 5 ≤ D) (hn : D ≤ S.U.card) (hn' : 0 < S.U.card)
    (hm : S.miss.card ≤ 3*S.U.card^2) :
    2000*(cold S (heavy S D)).card < S.U.card := by
  let Y := heavy S D
  let Z := cold S Y
  by_contra! hz
  have hzu : Z ⊆ S.U := filter_subset ..
  have iterate (i : ℕ) (hi : i ≤ S.d - 4) :
      ∃ Q W : Finset ℕ, Q.card = i ∧ W ⊆ Z ∧ S.U.card ≤ scale i * W.card ∧
        ∀ x ∈ W, Q ⊆ S.partners Y x := by
    induction i with
    | zero =>
      exact ⟨∅, Z, card_empty, Subset.rfl, hz, fun _ _ => empty_subset _⟩
    | succ i ih =>
      obtain ⟨Q,W,hq,hw,hwsize,hp⟩ := ih (by omega)
      have hwu := hw.trans hzu
      have h5 : step (scale i) ≤ D := by
        have hd9 := S.d9
        exact (scale_mono (show i+1 ≤ 5 by omega)).trans hd
      obtain ⟨t,ht,htsize⟩ := extract hl S W Q (scale i) hwu (by omega)
        (scale_pos i) (h5.trans hn) hwsize hm
      obtain ⟨htu, htq⟩ := mem_sdiff.mp ht
      have hsub : S.partners W t ⊆ S.partners S.U t := filter_subset_filter _ hwu
      have hty : t ∈ Y := mem_filter.mpr
        ⟨htu, htsize.trans (Nat.mul_le_mul h5 (card_le_card hsub))⟩
      refine ⟨insert t Q, S.partners W t, by rw [card_insert_of_notMem htq,hq],
        (filter_subset ..).trans hw, htsize, ?_⟩
      intro x hx
      obtain ⟨hxw, htx⟩ := mem_filter.mp hx
      exact insert_subset (mem_filter.mpr ⟨hty, by rwa [pair_comm]⟩) (hp x hxw)
  obtain ⟨Q,W,hq,hw,hcard,hp⟩ := iterate _ le_rfl
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < W.card from
    (Nat.pos_of_mul_pos_left (hn'.trans_le hcard)))
  have hsmall : (S.partners Y x).card < S.d - 4 := (mem_filter.mp (hw hx)).2
  have hle := card_le_card (hp x hx)
  omega

end Rich

/-- Removing the frequent vertices and the vertices with too few
frequent partners costs at most a thousandth of the ground set. -/
theorem many (hl : LocalLemma) : ManyLemma := by
  let D := Rich.scale 5
  refine ⟨72000*D+4, ?_⟩
  intro S hn hm
  have h4 : 4 ≤ S.U.card := by omega
  let Y := Rich.heavy S D
  let Z := Rich.cold S Y
  let V := S.U \ (Z ∪ Y)
  have hy : Y.card ≤ 36*D := Rich.heavy_bound S D h4 hm
  have hz : 2000*Z.card < S.U.card :=
    Rich.cold_bound hl S D le_rfl (by omega) (by omega) hm
  refine ⟨V, Y, sdiff_subset, filter_subset .., ?_, ?_, ?_⟩
  · exact disjoint_left.mpr fun x hx ht => (mem_sdiff.mp hx).2 (mem_union_right _ ht)
  · intro x hx
    obtain ⟨hxu,hx'⟩ := mem_sdiff.mp hx
    by_contra! hlow
    exact hx' (mem_union_left _ (mem_filter.mpr ⟨hxu, hlow⟩))
  · have hle : S.U.card ≤ V.card + (Z ∪ Y).card := card_le_card_sdiff_add_card
    have := card_union_le Z Y
    omega


namespace ThresholdBound

theorem twice_choose (n : ℕ) : 2 * (n+1).choose 2 = (n+1)*n := by
  rw [mul_comm 2,Nat.choose_succ_right_eq (n+1) 1,Nat.choose_one_right]
  simp

theorem twice_step (n : ℕ) (h : 0 < n) :
    2 * base (n+1) = 2 * base n + (n^2+n+2) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  unfold base
  rw [Nat.choose_succ_succ' (m+1) 1,Nat.choose_succ_succ' (m+1) 2,Nat.choose_one_right]
  have c := twice_choose m
  nlinarith

theorem telescoping (k N r : ℕ) (h : k+4+r ≤ N) :
    2 * base (k+4+r) ≤ 2 * base (k+4) + r*N^2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hi := ih (by omega)
    have p : (k+4+r+1)^2 ≤ N^2 := Nat.pow_le_pow_left h _
    rw [← Nat.add_assoc,twice_step _ (by omega),Nat.succ_mul]
    linarith

theorem quadratic_le (k : ℕ) (hk : 40 ≤ k) :
    1+(k+13)+(k+13).choose 2 ≤ base (k+3) := by
  have h : 100 ≤ (k+3).choose 2 :=
    le_trans (by decide : 100 ≤ Nat.choose 43 2) (Nat.choose_le_choose 2 (by omega))
  have c := Nat.choose_succ_right_eq (k+3) 2
  rw [show k+3-2 = k+1 by omega] at c
  have a := twice_choose (k+12)
  have b := twice_choose (k+2)
  unfold base
  linarith [Nat.mul_le_mul_right (k+1) h]

theorem base_le (k : ℕ) : 100 * base (k+3) + k^2 ≤ 100 * base (k+4) := by
  have h := twice_step (k+3) (by omega)
  rw [show k+3+1 = k+4 by omega] at h
  linarith [Nat.zero_le (k^2)]

theorem sys_deficit (S : Sys) (k t : ℕ)
    (hu : S.U.card = k + S.d) (h : t+S.miss.card ≤ base S.U.card)
    (c : (50*(S.d-4)+1) * S.U.card^2 ≤ 100 * S.miss.card) :
    100*t + k^2 ≤ 100 * base (k+4) := by
  have h4 := S.d4
  have e : k+4+(S.d-4) = S.U.card := by omega
  have b := telescoping k S.U.card (S.d-4) e.le
  rw [e] at b
  have a : k^2 ≤ S.U.card^2 := Nat.pow_le_pow_left (by omega) _
  linarith

end ThresholdBound

open ThresholdBound in
/-- At every sufficiently large k, all safe families lose at least k²/100
from the count of subsets of size at most three on k+4 points. -/
theorem quadratic_deficit (hc : Compressed) (hm : ManyLemma) (hn : CountLemma) :
    ∃ K : ℕ, ∀ k s : ℕ, K ≤ k → ¬ Works 15 k s →
      100*s + k^2 ≤ 100 * base (k+4) := by
  obtain ⟨M,hm⟩ := hm
  obtain ⟨N,hn⟩ := hn
  refine ⟨M+N+40,?_⟩
  intro k s hk hw
  have b := base_le k
  have q := quadratic_le k (by omega)
  rcases hc k s hw with h|h|h|⟨S,hu,h⟩
  · omega
  · omega
  · omega
  apply sys_deficit S k s hu h
  by_cases m : S.miss.card ≤ 3*S.U.card^2
  · obtain ⟨V,Y,hv,hy,hd,hdeg,large⟩ := hm S (by omega) m
    exact hn S V Y (by omega) hv hy hd hdeg large
  · have h9 := S.d9
    have a : 50*(S.d-4)+1 ≤ 300 := by omega
    exact (Nat.mul_le_mul_right _ a).trans (by omega)

theorem upper (hc : Compressed) (hm : ManyLemma) (hn : CountLemma) : Top := by
  obtain ⟨K,hK⟩ := quadratic_deficit hc hm hn
  intro L
  refine ⟨K+100*L+1,?_⟩
  intro k hk
  have lk : 100*(L*k) < k^2 := by
    rw [← mul_assoc,pow_two]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have b := ThresholdBound.base_le k
  refine ⟨base (k+4)-L*k,?_,by omega⟩
  by_contra h
  have := hK k _ (by omega) h
  omega

namespace Poly
open Polynomial Filter

lemma sign (P : Polynomial ℚ) :
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < P.eval (n : ℚ)) ∨
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → P.eval (n : ℚ) ≤ 0) := by
  rcases le_or_gt P.degree 0 with h | h
  · rw [Polynomial.eq_C_of_degree_le_zero h]
    rcases lt_or_ge 0 (P.coeff 0) with hpos | hnonpos
    · exact .inl ⟨0, fun _ _ => by simpa using hpos⟩
    · exact .inr ⟨0, fun _ _ => by simpa using hnonpos⟩
  have cast : Tendsto (fun n : ℕ => (n : ℚ)) atTop atTop := tendsto_natCast_atTop_atTop
  rcases le_total 0 P.leadingCoeff with hpos | hnonpos
  · left
    have lim := (P.tendsto_atTop_of_leadingCoeff_nonneg h hpos).comp cast
    exact (lim.eventually_gt_atTop 0).exists_forall_of_atTop
  · right
    have lim := (P.tendsto_atBot_of_leadingCoeff_nonpos h hnonpos).comp cast
    exact (lim.eventually_le_atBot 0).exists_forall_of_atTop

lemma base_step (n : ℕ) : base (n+1) = base n + (1 + n + n.choose 2) := by
  unfold base
  rw [Nat.choose_succ_succ' n 1, Nat.choose_succ_succ' n 2, Nat.choose_one_right]
  norm_num
  omega

lemma base_twice (n : ℕ) :
    (base (n+2) : ℤ) - 2 * base (n+1) + base n = (n : ℤ) + 1 := by
  rw [base_step (n+1), base_step n, Nat.choose_succ_succ' n 1, Nat.choose_one_right]
  norm_num
  omega

lemma odd (a s : ℕ) (hb : base (2*a+1+3) + (a+2)^2 < s) :
    (base (2*a+1+4) : ℤ) - s < (a : ℤ)^2 + 5*a + 7 := by
  rw [base_step (2*a+1+3)]
  rw [Nat.choose_two_right]
  rw [show 2*a+1+3-1 = 2*a+3 by omega]
  have he : (2*a+1+3)*(2*a+3) = 2*(2*a^2+7*a+6) := by ring
  rw [he, Nat.mul_div_cancel_left _ (by decide : (0:ℕ) < 2)]
  have h : (base (2*a+1+3) : ℤ) + ((a : ℤ)+2)^2 < s := by exact_mod_cast hb
  push_cast
  linarith

def second (g : ℕ → ℤ) (n : ℕ) : ℤ := g (n+2) - 2*g (n+1) + g n

/-- Pascal gives the second difference of the translated base as k + 5. -/
lemma sign_second (f : Polynomial ℚ) (s : ℕ → ℕ)
    (hs : ∀ n, (s n : ℚ) = f.eval (n : ℚ))
    (g : ℕ → ℤ) (hg : ∀ n, g n = (base (n+4) : ℤ) - s n) :
    (∃ K, ∀ n, K ≤ n → 0 < second g n) ∨
    (∃ K, ∀ n, K ≤ n → second g n ≤ 0) := by
  let p : Polynomial ℚ := X + 5 - (f.comp (X+2) - 2*f.comp (X+1) + f)
  have ev (n : ℕ) : p.eval (n : ℚ) = (second g n : ℚ) := by
    have eq : ((base (n+2+4)) : ℚ) - 2 * base (n+1+4) + base (n+4) = (n : ℚ) + 5 := by
      have cast : (base (n+4+2) : ℚ) - 2 * base (n+4+1) + base (n+4) = (n+4 : ℕ) + (1 : ℚ) := by
        exact_mod_cast base_twice (n+4)
      push_cast at cast
      linarith
    unfold second
    rw [hg, hg, hg]
    push_cast
    rw [hs, hs, hs]
    simp only [p, eval_sub, eval_add, eval_mul, eval_X, eval_comp, eval_ofNat, eval_one]
    push_cast
    linarith
  rcases sign p with ⟨K, h⟩ | ⟨K, h⟩
  · refine .inl ⟨K, fun n hn => ?_⟩
    have a := h n hn
    rw [ev] at a
    exact_mod_cast a
  · refine .inr ⟨K, fun n hn => ?_⟩
    have a := h n hn
    rw [ev] at a
    exact_mod_cast a

/-- An eventually positive integer second difference is at least one. -/
lemma accel (g : ℕ → ℤ) (K : ℕ) (h : ∀ n, K ≤ n → 0 < second g n)
    (h₀ : 0 ≤ g K) (h₁ : 0 ≤ g (K+1)) (r : ℕ) :
    (r : ℤ) - g K ≤ g (K+r+1) - g (K+r) ∧
    (r : ℤ)*((r : ℤ) - 1 - 2*g K) ≤ 2*g (K+r) := by
  induction r with
  | zero =>
    simp only [Nat.add_zero, Nat.cast_zero, zero_mul]
    constructor <;> omega
  | succ r ih =>
    have a := h (K+r) (by omega)
    unfold second at a
    have e : K+r.succ = K+r+1 := by omega
    rw [e, Nat.cast_succ]
    constructor
    · rw [show K+r+1+1 = K+r+2 by omega]
      omega
    · linarith [ih.1, ih.2]

/-- An eventually nonpositive second difference gives a linear upper bound. -/
lemma decel (g : ℕ → ℤ) (K : ℕ) (h : ∀ n, K ≤ n → second g n ≤ 0) (r : ℕ) :
    g (K+r+1) - g (K+r) ≤ g (K+1) - g K ∧
    g (K+r) ≤ g K + (r : ℤ)*(g (K+1) - g K) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have a := h (K+r) (by omega)
    unfold second at a
    have e : K+r.succ = K+r+1 := by omega
    rw [e, Nat.cast_succ]
    constructor
    · rw [show K+r+1+1 = K+r+2 by omega]
      omega
    · linarith [ih.1, ih.2]

lemma against_bot (g : ℕ → ℤ) (K : ℕ)
    (h : ∀ n, K ≤ n → 0 < second g n)
    (h₀ : 0 ≤ g K) (h₁ : 0 ≤ g (K+1))
    (bound : ∀ a : ℕ, g (2*a+1) < (a : ℤ)^2 + 5*a + 7) : False := by
  let a := 4*(K + (g K).toNat + 10)
  let r := 7*K + 8*(g K).toNat + 81
  have eqn : K + r = 2*a + 1 := by
    unfold r a
    omega
  have lb := (accel g K h h₀ h₁ r).2
  rw [eqn] at lb
  have ub := bound a
  unfold r a at lb
  unfold a at ub
  push_cast at lb ub
  rw [Int.toNat_of_nonneg h₀] at lb ub
  have hk : 0 ≤ (K : ℤ) := by positivity
  linarith only [lb, ub, hk, h₀, sq_nonneg (K : ℤ), sq_nonneg (g K), mul_nonneg hk h₀]

lemma against_top (g : ℕ → ℤ) (K : ℕ)
    (h : ∀ n, K ≤ n → second g n ≤ 0)
    (h₀ : 0 ≤ g K) (h₁ : 0 ≤ g (K+1))
    (bound : ∀ L : ℕ, ∃ R : ℕ, ∀ k : ℕ, R ≤ k → (L : ℤ) * k ≤ g k) : False := by
  obtain ⟨R, hR⟩ := bound ((g (K+1)).toNat+1)
  have lb := hR (K+(R+1)) (by omega)
  have ub := (decel g K h (R+1)).2
  push_cast at lb ub
  rw [Int.toNat_of_nonneg h₁] at lb
  have hk : 0 ≤ (K : ℤ) := by positivity
  have hr : 0 ≤ (R : ℤ) := by positivity
  linarith only [lb, ub, hk, hr, mul_nonneg hk h₁, mul_nonneg hr h₀]

end Poly

/-- The gap below the translated Sauer bound is superlinear, but on
    odd arguments it grows too slowly for positive integral second differences. -/
theorem noPoly (hb : Bot) (ht : Top) : ¬ Thresholds := by
  rintro ⟨f, hf⟩
  choose s hs least using hf
  let g (k : ℕ) : ℤ := (base (k+4) : ℤ) - s k
  have growth (L : ℕ) : ∃ R : ℕ, ∀ k : ℕ, R ≤ k → (L : ℤ)*k ≤ g k := by
    obtain ⟨R, hR⟩ := ht L
    refine ⟨R, fun k hk => ?_⟩
    obtain ⟨w, hw, hw'⟩ := hR k hk
    have hsk : s k ≤ w := (least k).2 hw
    have le : (s k : ℤ) + (L : ℤ)*k ≤ base (k+4) := by
      exact_mod_cast (Nat.add_le_add_right hsk (L*k)).trans hw'
    unfold g
    linarith
  obtain ⟨R, hR⟩ := growth 0
  have nn (k : ℕ) (hk : R ≤ k) : 0 ≤ g k := by simpa using hR k hk
  rcases Poly.sign_second f s hs g (fun _ => rfl) with ⟨N, hN⟩ | ⟨N, hN⟩
  · apply Poly.against_bot g (N+R) (fun n hn => hN n (by omega))
      (nn _ (by omega)) (nn _ (by omega))
    intro a
    exact Poly.odd a _ (hb a _ (least _).1)
  · exact Poly.against_top g (N+R) (fun n hn => hN n (by omega))
      (nn _ (by omega)) (nn _ (by omega)) growth


theorem obstruction : ¬ Thresholds :=
  noPoly lower (upper compressed (many localLt) (countMiss fourLt))

end Frankl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233319.main) := by
  intro h
  exact Frankl.obstruction (h 15 (by decide))
