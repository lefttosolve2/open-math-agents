import OMAStatements.S_mo_186126
import Mathlib

namespace OMA.X_mo_186126

open OMA.S_mo_186126.CorridorCount OMA.S_mo_186126.CorridorGrid
  OMA.S_mo_186126.CorridorSampling
open scoped Classical

section FiniteFamilies

variable {E : Type*} [DecidableEq E]

noncomputable def admissible (P : Finset (Finset E)) (r d : List E) : Finset (Finset E) :=
  P.filter fun T => fits T r d

lemma mem_admissible {P : Finset (Finset E)} {r d : List E} {T : Finset E} :
    T ∈ admissible P r d ↔ T ∈ P ∧ fits T r d := Finset.mem_filter

lemma fits_include (T : Finset E) (r d : List E) (e : E) :
    fits T (e :: r) d ↔ fits T r d ∧ e ∈ T := by
  simp only [fits, List.mem_cons, forall_eq_or_imp]
  tauto

lemma fits_exclude (T : Finset E) (r d : List E) (e : E) :
    fits T r (e :: d) ↔ fits T r d ∧ e ∉ T := by
  simp only [fits, List.mem_cons, forall_eq_or_imp]
  tauto

lemma split_card (P : Finset (Finset E)) (r d : List E) (e : E) :
    (admissible P r (e :: d)).card + (admissible P (e :: r) d).card =
      (admissible P r d).card := by
  have h₁ : (admissible P r d).filter (fun T => e ∈ T) = admissible P (e :: r) d := by
    ext T
    simp only [Finset.mem_filter, mem_admissible, fits_include]
    tauto
  have h₂ : (admissible P r d).filter (fun T => e ∉ T) = admissible P r (e :: d) := by
    ext T
    simp only [Finset.mem_filter, mem_admissible, fits_exclude]
    tauto
  rw [add_comm, ← h₁, ← h₂]
  exact Finset.card_filter_add_card_filter_not (fun T => e ∈ T)

lemma force_count (P : Finset (Finset E)) (oracle : List E → ℤ)
    (h : ∀ d, oracle d = ((admissible P [] d).card : ℤ)) (r d : List E) :
    force oracle r d = ((admissible P r d).card : ℤ) := by
  induction r generalizing d with
  | nil => exact h d
  | cons e r ih =>
    rw [force, ih, ih]
    have hs := split_card P r d e
    omega

def fitsPattern (T : Finset E) (b : List E × List E) : Prop := fits T b.1 b.2

noncomputable def avoids (P : Finset (Finset E)) (bs : List (List E × List E)) :
    Finset (Finset E) := P.filter fun T => ∀ b ∈ bs, ¬ fitsPattern T b

lemma mem_avoids {P : Finset (Finset E)} {bs : List (List E × List E)} {T : Finset E} :
    T ∈ avoids P bs ↔ T ∈ P ∧ ∀ b ∈ bs, ¬ fitsPattern T b := Finset.mem_filter

lemma fits_append (T : Finset E) (r d : List E) (b : List E × List E) :
    fits T (b.1 ++ r) (b.2 ++ d) ↔ fits T r d ∧ fitsPattern T b := by
  simp only [fitsPattern, fits, List.mem_append, or_imp, forall_and]
  tauto

lemma avoid_count (P : Finset (Finset E)) (oracle : List E → ℤ)
    (h : ∀ d, oracle d = ((admissible P [] d).card : ℤ))
    (bs : List (List E × List E)) (r d : List E) :
    avoid oracle bs r d = ((admissible (avoids P bs) r d).card : ℤ) := by
  induction bs generalizing r d with
  | nil =>
    have he : avoids P [] = P := by ext T; simp [mem_avoids]
    rw [avoid, he]
    exact force_count P oracle h r d
  | cons b bs ih =>
    have h₁ : (admissible (avoids P bs) r d).filter (fun T => fitsPattern T b) =
        admissible (avoids P bs) (b.1 ++ r) (b.2 ++ d) := by
      ext T
      simp only [Finset.mem_filter, mem_admissible, fits_append]
      tauto
    have h₂ : (admissible (avoids P bs) r d).filter (fun T => ¬ fitsPattern T b) =
        admissible (avoids P (b :: bs)) r d := by
      ext T
      simp only [Finset.mem_filter, mem_admissible, mem_avoids, List.mem_cons, forall_eq_or_imp]
      tauto
    have hc := Finset.card_filter_add_card_filter_not (s := admissible (avoids P bs) r d)
      (fun T => fitsPattern T b)
    rw [h₁, h₂] at hc
    rw [avoid, ih, ih]
    omega

lemma decode_properties (P : Finset (Finset E)) (ways : List E → List E → ℕ)
    (hw : ∀ r d, ways r d = (admissible P r d).card)
    (es r d : List E)
    (hcover : ∀ T ∈ admissible P r d, T ⊆ (r ++ es).toFinset) :
    (∀ i < ways r d, decode ways es r d i ∈ admissible P r d) ∧
    (∀ i j, i < ways r d → j < ways r d → decode ways es r d i = decode ways es r d j → i = j) := by
  induction es generalizing r d with
  | nil =>
    have hex (T : Finset E) (hT : T ∈ admissible P r d) : T = r.toFinset := by
      exact Finset.Subset.antisymm (by simpa using hcover T hT)
        (fun e he => (mem_admissible.mp hT).2.1 e (List.mem_toFinset.mp he))
    have hs : admissible P r d ⊆ {r.toFinset} := by
      intro T hT
      exact Finset.mem_singleton.mpr (hex T hT)
    have hc : ways r d ≤ 1 := by rw [hw, ← Finset.card_singleton r.toFinset]; exact Finset.card_le_card hs
    refine ⟨fun i hi => ?_, fun i j hi hj _ => by omega⟩
    have hp : 0 < (admissible P r d).card := by rw [← hw]; omega
    obtain ⟨T, hT⟩ := Finset.card_pos.mp hp
    simpa only [decode, hex T hT] using hT
  | cons e es ih =>
    have hcard : ways r (e :: d) + ways (e :: r) d = ways r d := by
      simp only [hw, split_card]
    have hc₀ (T : Finset E) (hT : T ∈ admissible P r (e :: d)) : T ⊆ (r ++ es).toFinset := by
      obtain ⟨hP, hfit⟩ := mem_admissible.mp hT
      obtain ⟨hf, hne⟩ := (fits_exclude T r d e).mp hfit
      intro x hx
      have hx' := hcover T (mem_admissible.mpr ⟨hP, hf⟩) hx
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hx' ⊢
      exact hx'.elim Or.inl fun hh => hh.elim (fun h => False.elim (hne (h ▸ hx))) Or.inr
    have hc₁ (T : Finset E) (hT : T ∈ admissible P (e :: r) d) : T ⊆ ((e :: r) ++ es).toFinset := by
      obtain ⟨hP, hfit⟩ := mem_admissible.mp hT
      obtain ⟨hf, he⟩ := (fits_include T r d e).mp hfit
      intro x hx
      have hx' := hcover T (mem_admissible.mpr ⟨hP, hf⟩) hx
      simpa only [List.mem_toFinset, List.mem_append, List.cons_append, List.mem_cons, or_left_comm] using hx'
    have h₀ := ih r (e :: d) hc₀
    have h₁ := ih (e :: r) d hc₁
    constructor
    · intro i hi
      rw [decode]
      split
      · rename_i h
        obtain ⟨hP, hf⟩ := mem_admissible.mp (h₀.1 i h)
        exact mem_admissible.mpr ⟨hP, ((fits_exclude _ r d e).mp hf).1⟩
      · rename_i h
        obtain ⟨hP, hf⟩ := mem_admissible.mp (h₁.1 (i - ways r (e :: d)) (by omega))
        exact mem_admissible.mpr ⟨hP, ((fits_include _ r d e).mp hf).1⟩
    · intro i j hi hj he
      rw [decode, decode] at he
      by_cases hi₀ : i < ways r (e :: d) <;> by_cases hj₀ : j < ways r (e :: d)
      · rw [if_pos hi₀, if_pos hj₀] at he
        exact h₀.2 i j hi₀ hj₀ he
      · rw [if_pos hi₀, if_neg hj₀] at he
        have hi' := (fits_exclude _ r d e).mp (mem_admissible.mp (h₀.1 _ hi₀)).2
        have hj' := (fits_include _ r d e).mp (mem_admissible.mp (h₁.1 (j - ways r (e :: d)) (by omega))).2
        exact (hi'.2 (he.symm ▸ hj'.2)).elim
      · rw [if_neg hi₀, if_pos hj₀] at he
        have hi' := (fits_include _ r d e).mp (mem_admissible.mp (h₁.1 (i - ways r (e :: d)) (by omega))).2
        have hj' := (fits_exclude _ r d e).mp (mem_admissible.mp (h₀.1 _ hj₀)).2
        exact (hj'.2 (he ▸ hi'.2)).elim
      · rw [if_neg hi₀, if_neg hj₀] at he
        have h := h₁.2 _ _ (by omega) (by omega) he
        omega

end FiniteFamilies

lemma ordinary_count {r c : ℕ} (d : List (Edge r c)) :
    ordinaryTreeCount r c d = ((admissible (trees r c) [] d).card : ℤ) := by
  unfold ordinaryTreeCount
  apply congrArg Int.ofNat
  apply congrArg Finset.card
  ext T
  simp only [trees, Finset.mem_filter, Finset.mem_powerset, mem_admissible, fits,
    List.not_mem_nil, false_implies, implies_true, true_and]
  constructor
  · rintro ⟨hT, htree⟩
    exact ⟨⟨fun e he => (Finset.mem_sdiff.mp (hT he)).1, htree⟩,
      fun e hed heT => (Finset.mem_sdiff.mp (hT heT)).2 (List.mem_toFinset.mpr hed)⟩
  · rintro ⟨⟨hT, htree⟩, hd⟩
    exact ⟨fun e he => Finset.mem_sdiff.mpr ⟨hT he, fun hed => hd e (List.mem_toFinset.mp hed) he⟩,
      htree⟩

lemma edge_adj {r c : ℕ} (T : Finset (Edge r c)) (x y : Cell r c) :
    (edgeGraph T).Adj x y ↔ s(x, y) ∈ T ∧ x ≠ y := SimpleGraph.fromEdgeSet_adj (T : Set (Edge r c))

lemma mem_pattern_deleted {r c : ℕ} {v a b : Cell r c} {e : Edge r c} :
    e ∈ (pattern v a b).2 ↔ ∃ w, (grid r c).Adj v w ∧ w ≠ a ∧ w ≠ b ∧ e = s(v, w) := by
  simp only [pattern, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨w, h₁, h₂⟩
  · exact ⟨w, h₁.1, h₁.2.1, h₁.2.2, h₂.symm⟩
  · exact ⟨w, ⟨h₁, h₂.1, h₂.2.1⟩, h₂.2.2.symm⟩

lemma pattern_corridor {r c : ℕ} {T : Finset (Edge r c)} (hT : T ⊆ gridEdges r c) :
    hasCorridor T ↔ ∃ b ∈ patterns r c, fitsPattern T b := by
  constructor
  · rintro ⟨v, a, b, hop, h⟩
    refine ⟨pattern v a b, ?_, ?_⟩
    · unfold patterns
      apply List.mem_map.mpr
      exact ⟨(v,a,b), by simpa using hop, rfl⟩
    · refine ⟨?_, ?_⟩
      · intro e he
        simp only [pattern, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact (edge_adj T v a |>.mp ((h a).mpr (Or.inl rfl))).1
        · exact (edge_adj T v b |>.mp ((h b).mpr (Or.inr rfl))).1
      · intro e he heT
        obtain ⟨w, hw, ha, hb, rfl⟩ := mem_pattern_deleted.mp he
        exact ((h w).mp ((edge_adj T v w).mpr ⟨heT, hw.ne⟩)).elim ha hb
  · rintro ⟨p, hp, h⟩
    obtain ⟨⟨v, a, b⟩, hmem, rfl⟩ := List.mem_map.mp hp
    have hop : opposite v a b := by simpa only [Finset.mem_toList, Finset.mem_filter,
      Finset.mem_univ, true_and] using hmem
    refine ⟨v, a, b, hop, fun w => ?_⟩
    rw [edge_adj]
    constructor
    · rintro ⟨he, hne⟩
      by_contra! hh
      have hg : (grid r c).Adj v w := SimpleGraph.mem_edgeFinset.mp (hT he)
      exact h.2 _ (mem_pattern_deleted.mpr ⟨w, hg, hh.1, hh.2, rfl⟩) he
    · rintro (rfl | rfl)
      · exact ⟨h.1 _ (by simp [pattern]), hop.1.ne⟩
      · exact ⟨h.1 _ (by simp [pattern]), hop.2.1.ne⟩

lemma avoids_eq {r c : ℕ} : avoids (trees r c) (patterns r c) = corridorFreeTrees r c := by
  ext T
  simp only [mem_avoids, corridorFreeTrees, Finset.mem_filter]
  apply and_congr_right
  intro h
  have hT := Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
  rw [pattern_corridor hT]
  push Not
  rfl

end OMA.X_mo_186126

open OMA.X_mo_186126 OMA.S_mo_186126.CorridorGrid OMA.S_mo_186126.CorridorSampling
open scoped Classical

theorem OMA.solution : type_of% @OMA.S_mo_186126.main := by
  intro r c
  have hc (req del : List (Edge r c)) :
      corridorCount r c req del = ((admissible (corridorFreeTrees r c) req del).card : ℤ) := by
    unfold corridorCount
    rw [avoid_count _ _ ordinary_count, avoids_eq]
  refine ⟨hc, ?_⟩
  let P := corridorFreeTrees r c
  let ways (req del : List (Edge r c)) := (corridorCount r c req del).toNat
  have hw (req del) : ways req del = (admissible P req del).card := by simp [ways, hc, P]
  have hempty : admissible P [] [] = P := by ext T; simp [mem_admissible, OMA.S_mo_186126.CorridorCount.fits]
  have hcount : ways [] [] = P.card := by rw [hw, hempty]
  have hcov (T : Finset (Edge r c)) (hT : T ∈ admissible P [] []) :
      T ⊆ ([] ++ (gridEdges r c).toList).toFinset := by
    rw [hempty] at hT
    simpa using Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1
  obtain ⟨hm, hinj⟩ := decode_properties P ways hw (gridEdges r c).toList [] [] hcov
  let fn (i : Fin P.card) : P :=
    ⟨decode ways (gridEdges r c).toList [] [] i.val, by
      show _ ∈ P
      have h := hm i.val (by rw [hcount]; exact i.isLt)
      rw [hempty] at h
      exact h⟩
  have hi : Function.Injective fn := fun i j h => Fin.ext
    (hinj i j (by rw [hcount]; exact i.isLt) (by rw [hcount]; exact j.isLt) (congrArg Subtype.val h))
  have hb : Function.Bijective fn := ⟨hi, (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi, by simp⟩ |>.surjective⟩
  exact ⟨Equiv.ofBijective fn hb, fun _ => rfl⟩
