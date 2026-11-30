import OMAStatements.S_arxiv_2208_00117
import Mathlib

namespace OMA.P_arxiv_2208_00117
open OMA.S_arxiv_2208_00117

variable {V : Type*} (G : SimpleGraph V)

def Eset (S : Finset V) : Set (Sym2 V) := {e | e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ S}

def Mat (S : Finset V) : Prop := ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj a c → b = c

theorem mem_Eset (S : Finset V) (x y : V) :
    s(x, y) ∈ Eset G S ↔ G.Adj x y ∧ x ∈ S ∧ y ∈ S := by
  simp [Eset, Sym2.mem_iff]

theorem Eset_erase [DecidableEq V] (S : Finset V) (hM : Mat G S) {a b : V} (ha : a ∈ S)
    (hb : b ∈ S) (hab : G.Adj a b) : Eset G (S.erase a) = Eset G S \ {s(a, b)} := by
  ext e
  induction e using Sym2.ind with
  | h x y =>
    simp only [Set.mem_diff, Set.mem_singleton_iff, mem_Eset, Finset.mem_erase, Sym2.eq_iff]
    constructor
    · rintro ⟨hxy, ⟨hxa, hx⟩, ⟨hya, hy⟩⟩
      exact ⟨⟨hxy, hx, hy⟩, by rintro (⟨rfl, -⟩ | ⟨-, rfl⟩) <;> simp_all⟩
    · rintro ⟨⟨hxy, hx, hy⟩, hne⟩
      refine ⟨hxy, ⟨?_, hx⟩, ⟨?_, hy⟩⟩
      · rintro rfl
        exact hne (Or.inl ⟨rfl, hM x hx b hb y hy hab hxy ▸ rfl⟩)
      · rintro rfl
        exact hne (Or.inr ⟨hM y hy b hb x hx hab hxy.symm ▸ rfl, rfl⟩)

theorem Eset_insert_iso [DecidableEq V] (S : Finset V) {v : V}
    (hv : ∀ u ∈ S, ¬ G.Adj v u) : Eset G (insert v S) = Eset G S := by
  ext e
  induction e using Sym2.ind with
  | h x y =>
    simp only [mem_Eset, Finset.mem_insert]
    constructor
    · rintro ⟨hxy, hx, hy⟩
      rcases hx with rfl | hx
      · rcases hy with rfl | hy
        · exact absurd hxy (G.loopless.irrefl _)
        · exact absurd hxy (hv y hy)
      · rcases hy with rfl | hy
        · exact absurd hxy.symm (hv x hx)
        · exact ⟨hxy, hx, hy⟩
    · rintro ⟨hxy, hx, hy⟩
      exact ⟨hxy, Or.inr hx, Or.inr hy⟩

theorem Eset_insert_one [DecidableEq V] (S : Finset V) {v u : V} (hvS : v ∉ S) (hu : u ∈ S)
    (hvu : G.Adj v u) (hv : ∀ w ∈ S, G.Adj v w → w = u) :
    Eset G (insert v S) = insert s(v, u) (Eset G S) := by
  ext e
  induction e using Sym2.ind with
  | h x y =>
    simp only [mem_Eset, Finset.mem_insert, Set.mem_insert_iff, Sym2.eq_iff]
    constructor
    · rintro ⟨hxy, hx, hy⟩
      rcases hx with rfl | hx
      · rcases hy with rfl | hy
        · exact absurd hxy (G.loopless.irrefl _)
        · exact Or.inl (Or.inl ⟨rfl, hv y hy hxy⟩)
      · rcases hy with rfl | hy
        · exact Or.inl (Or.inr ⟨hv x hx hxy.symm, rfl⟩)
        · exact Or.inr ⟨hxy, hx, hy⟩
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hxy, hx, hy⟩)
      · exact ⟨hvu, Or.inl rfl, Or.inr hu⟩
      · exact ⟨hvu.symm, Or.inr hu, Or.inl rfl⟩
      · exact ⟨hxy, Or.inr hx, Or.inr hy⟩

theorem bound [Fintype V] (S : Finset V) (hM : Mat G S) :
    S.card ≤ G.indepNum + (Eset G S).ncard := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases h : ∃ a ∈ S, ∃ b ∈ S, G.Adj a b
    · obtain ⟨a, ha, b, hb, hab⟩ := h
      have hM' : Mat G (S.erase a) := fun x hx y hy z hz =>
        hM x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) z
          (Finset.mem_of_mem_erase hz)
      have h1 := ih (S.erase a) (Finset.erase_ssubset ha) hM'
      rw [Eset_erase G S hM ha hb hab, Set.ncard_diff_singleton_of_mem
        ((mem_Eset G S a b).mpr ⟨hab, ha, hb⟩)] at h1
      have h2 : 0 < (Eset G S).ncard :=
        Set.ncard_pos (Set.toFinite _) |>.mpr ⟨_, (mem_Eset G S a b).mpr ⟨hab, ha, hb⟩⟩
      have h3 := Finset.card_erase_of_mem ha
      omega
    · push_neg at h
      have hind : G.IsIndepSet (S : Set V) := by
        intro x hx y hy _ hxy
        exact h x hx y hy hxy
      have := hind.card_le_indepNum
      omega

theorem aug_le [Fintype V] (k : ℕ) (S : Finset V) (hS : IsAugmentedIndepSet G k S) :
    k ≤ G.indepNum := by
  obtain ⟨r, hc, hr, hM, -⟩ := hS
  have := bound G S hM
  have hr' : (Eset G S).ncard = r := hr
  omega

theorem exists_aug [Fintype V] : ∃ S : Finset V, IsAugmentedIndepSet G G.indepNum S := by
  classical
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  set F := (Finset.univ : Finset (Finset V)).filter
    (fun S => Mat G S ∧ S.card = G.indepNum + (Eset G S).ncard) with hF
  have hIF : I ∈ F := by
    rw [hF, Finset.mem_filter]
    have hMI : Mat G I := by
      intro a ha b hb c hc hab
      exact absurd hab (hI.isIndepSet ha hb (G.ne_of_adj hab))
    have hEI : Eset G I = ∅ := by
      ext e
      induction e using Sym2.ind with
      | h x y =>
        simp only [mem_Eset, Set.mem_empty_iff_false, iff_false, not_and]
        intro hxy hx hy
        exact hI.isIndepSet hx hy (G.ne_of_adj hxy) hxy
    refine ⟨Finset.mem_univ _, hMI, ?_⟩
    rw [hEI, Set.ncard_empty, hI.card_eq, add_zero]
  obtain ⟨S, hSF, hmax⟩ := F.exists_max_image Finset.card ⟨I, hIF⟩
  rw [hF, Finset.mem_filter] at hSF
  obtain ⟨-, hM, hcard⟩ := hSF
  refine ⟨S, (Eset G S).ncard, hcard, rfl, hM, ?_⟩
  intro v hv
  by_contra hlt
  push_neg at hlt
  have hle : {u : V | u ∈ S ∧ G.Adj v u}.ncard ≤ 1 := by omega
  rcases (Set.ncard_le_one_iff_eq (Set.toFinite _)).mp hle with h0 | ⟨u, hu⟩
  · -- no neighbour in S
    have hiso : ∀ u ∈ S, ¬ G.Adj v u := by
      intro u hu hvu
      have : u ∈ {u : V | u ∈ S ∧ G.Adj v u} := ⟨hu, hvu⟩
      rw [h0] at this; exact this
    have hM' : Mat G (insert v S) := by
      intro a ha b hb c hc hab hac
      rw [Finset.mem_insert] at ha hb hc
      rcases ha with rfl | ha
      · rcases hb with rfl | hb
        · exact absurd hab (G.loopless.irrefl _)
        · exact absurd hab (hiso b hb)
      · rcases hb with rfl | hb
        · exact absurd hab.symm (hiso a ha)
        · rcases hc with rfl | hc
          · exact absurd hac.symm (hiso a ha)
          · exact hM a ha b hb c hc hab hac
    have := bound G (insert v S) hM'
    rw [Eset_insert_iso G S hiso, Finset.card_insert_of_notMem hv] at this
    omega
  · have huS : u ∈ S := by
      have : u ∈ {u : V | u ∈ S ∧ G.Adj v u} := by rw [hu]; rfl
      exact this.1
    have hvu : G.Adj v u := by
      have : u ∈ {u : V | u ∈ S ∧ G.Adj v u} := by rw [hu]; rfl
      exact this.2
    have honly : ∀ w ∈ S, G.Adj v w → w = u := by
      intro w hw hvw
      have : w ∈ {u : V | u ∈ S ∧ G.Adj v u} := ⟨hw, hvw⟩
      rw [hu] at this; exact this
    by_cases hw : ∃ w ∈ S, G.Adj u w
    · obtain ⟨w, hwS, huw⟩ := hw
      have hvS' : v ∉ S.erase u := fun h => hv (Finset.mem_of_mem_erase h)
      have hiso : ∀ x ∈ S.erase u, ¬ G.Adj v x := by
        intro x hx hvx
        exact (Finset.mem_erase.mp hx).1 (honly x (Finset.mem_of_mem_erase hx) hvx)
      have hM' : Mat G (insert v (S.erase u)) := by
        intro a ha b hb c hc hab hac
        rw [Finset.mem_insert] at ha hb hc
        rcases ha with rfl | ha
        · rcases hb with rfl | hb
          · exact absurd hab (G.loopless.irrefl _)
          · exact absurd hab (hiso b hb)
        · rcases hb with rfl | hb
          · exact absurd hab.symm (hiso a ha)
          · rcases hc with rfl | hc
            · exact absurd hac.symm (hiso a ha)
            · exact hM a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) c
                (Finset.mem_of_mem_erase hc) hab hac
      have := bound G (insert v (S.erase u)) hM'
      rw [Eset_insert_iso G (S.erase u) hiso, Finset.card_insert_of_notMem hvS',
        Finset.card_erase_of_mem huS, Eset_erase G S hM huS hwS huw,
        Set.ncard_diff_singleton_of_mem ((mem_Eset G S u w).mpr ⟨huw, huS, hwS⟩)] at this
      have h2 : 0 < (Eset G S).ncard :=
        Set.ncard_pos (Set.toFinite _) |>.mpr ⟨_, (mem_Eset G S u w).mpr ⟨huw, huS, hwS⟩⟩
      have h3 : 0 < S.card := Finset.card_pos.mpr ⟨u, huS⟩
      omega
    · push_neg at hw
      have hM' : Mat G (insert v S) := by
        intro a ha b hb c hc hab hac
        rw [Finset.mem_insert] at ha hb hc
        rcases ha with rfl | ha
        · rcases hb with rfl | hb
          · exact absurd hab (G.loopless.irrefl _)
          · rcases hc with rfl | hc
            · exact absurd hac (G.loopless.irrefl _)
            · rw [honly b hb hab, honly c hc hac]
        · rcases hb with rfl | hb
          · rcases hc with rfl | hc
            · rfl
            · have hau : a = u := honly a ha hab.symm
              subst hau
              exact absurd hac (hw c hc)
          · rcases hc with rfl | hc
            · have hau : a = u := honly a ha hac.symm
              subst hau
              exact absurd hab (hw b hb)
            · exact hM a ha b hb c hc hab hac
      have hmem : insert v S ∈ F := by
        rw [hF, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hM', ?_⟩
        rw [Eset_insert_one G S hv huS hvu honly, Finset.card_insert_of_notMem hv,
          Set.ncard_insert_of_notMem (fun h => hv ((mem_Eset G S v u).mp h).2.1)
            (Set.toFinite _)]
        omega
      have := hmax _ hmem
      rw [Finset.card_insert_of_notMem hv] at this
      omega

end OMA.P_arxiv_2208_00117

open OMA.S_arxiv_2208_00117 OMA.P_arxiv_2208_00117 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_00117.main := by
  intro V _ G k
  constructor
  · rintro rfl
    exact ⟨exists_aug G, fun k' hk' ⟨S, hS⟩ => absurd (aug_le G k' S hS) (by omega)⟩
  · rintro ⟨⟨S, hS⟩, hno⟩
    have h1 := aug_le G k S hS
    by_contra hne
    exact hno G.indepNum (by omega) (exists_aug G)
