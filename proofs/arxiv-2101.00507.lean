import OMAStatements.S_arxiv_2101_00507
import Mathlib


namespace OMA.Bol

open Finset

theorem choose_identity (a c : ℕ) :
    ((a + c + 1).choose a : ℚ) * (c + 1) = (a + c + 1) * ((a + c).choose a) := by
  have h := Nat.add_one_mul_choose_eq (a + c) c
  have h1 : (a + c).choose c = (a + c).choose a := (Nat.choose_symm_add).symm
  have h2 : (a + c + 1).choose (c + 1) = (a + c + 1).choose a := by
    have := @Nat.choose_symm_add a (c + 1)
    rw [← add_assoc] at this
    exact this.symm
  rw [h1, h2] at h
  exact_mod_cast h.symm

theorem term_le_one (a b : ℕ) : (1 : ℚ) / ((a + b).choose a) ≤ 1 := by
  have h : (1 : ℚ) ≤ ((a + b).choose a) := by exact_mod_cast Nat.choose_pos (by omega)
  rw [div_le_one (lt_of_lt_of_le one_pos h)]
  exact h

theorem row_sum {V : Type*} [DecidableEq V] (U A B : Finset V) (hAU : A ⊆ U) (hBU : B ⊆ U)
    (hAB : Disjoint A B) (hB : B.Nonempty) :
    ∑ x ∈ U, (if x ∉ A then (1 : ℚ) / ((A.card + (B.erase x).card).choose A.card) else 0)
      = U.card * (1 / ((A.card + B.card).choose A.card)) := by
  obtain ⟨c, hc⟩ : ∃ c, B.card = c + 1 := ⟨B.card - 1, by have := hB.card_pos; omega⟩
  set a := A.card with ha
  have hX : (0 : ℚ) < ((a + c).choose a) := by exact_mod_cast Nat.choose_pos (by omega)
  have hY : (0 : ℚ) < ((a + c + 1).choose a) := by exact_mod_cast Nat.choose_pos (by omega)
  have hX' : ((a + c).choose a : ℚ) ≠ 0 := ne_of_gt hX
  have hY' : ((a + c + 1).choose a : ℚ) ≠ 0 := ne_of_gt hY
  have hc' : ((c : ℚ) + 1) ≠ 0 := by positivity
  have key := choose_identity a c
  have hpt : ∀ x ∈ U, (if x ∉ A then (1 : ℚ) / ((a + (B.erase x).card).choose a) else 0)
      = (1 / ((a + c + 1).choose a : ℚ)) * (1 - (if x ∈ A then 1 else 0)
          + ((a : ℚ) / (c + 1)) * (if x ∈ B then 1 else 0)) := by
    intro x _
    by_cases hxA : x ∈ A
    · have hxB : x ∉ B := Finset.disjoint_left.mp hAB hxA
      rw [if_neg (not_not_intro hxA), if_pos hxA, if_neg hxB]
      ring
    · by_cases hxB : x ∈ B
      · rw [if_pos hxA, if_neg hxA, if_pos hxB, Finset.card_erase_of_mem hxB, hc,
          Nat.add_sub_cancel]
        have e : (1 : ℚ) / ((a + c + 1).choose a : ℚ) * (1 - 0 + (a : ℚ) / (c + 1) * 1)
            = (((a : ℚ) + c + 1) * ((a + c).choose a : ℚ)) / (((a + c + 1).choose a : ℚ) * (c + 1))
              * (1 / ((a + c).choose a : ℚ)) := by
          field_simp
          ring
        rw [e, ← key, div_self (mul_ne_zero hY' hc'), one_mul]
      · rw [if_pos hxA, if_neg hxA, if_neg hxB, Finset.erase_eq_of_notMem hxB, hc]
        simp [add_assoc]
  rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  simp only [Finset.sum_boole, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hAU,
    Finset.inter_eq_right.mpr hBU, hc, ← ha]
  push_cast
  have e1 : (a : ℚ) / (c + 1) * (c + 1) = a := by field_simp
  rw [e1, sub_add_cancel]
  simp only [add_assoc]
  ring

theorem empty_case {V ι : Type*} (A B : ι → Finset V) (I : Finset ι)
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ Disjoint (A i) (B j)) (i : ι) (hi : i ∈ I)
    (hBi : B i = ∅) :
    ∑ k ∈ I, (1 : ℚ) / (((A k).card + (B k).card).choose (A k).card) ≤ 1 := by
  have hI : I = {i} := by
    ext j
    rw [Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hji
      exact hcross j hj i hi hji (by rw [hBi]; exact Finset.disjoint_empty_right _)
    · rintro rfl
      exact hi
  rw [hI, Finset.sum_singleton]
  exact term_le_one _ _

theorem main {V ι : Type*} [DecidableEq V] (A : ι → Finset V) :
    ∀ (n : ℕ) (U : Finset V), U.card = n → ∀ (I : Finset ι) (B : ι → Finset V),
      (∀ i ∈ I, A i ⊆ U) → (∀ i ∈ I, B i ⊆ U) → (∀ i ∈ I, Disjoint (A i) (B i)) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ Disjoint (A i) (B j)) →
      ∑ k ∈ I, (1 : ℚ) / (((A k).card + (B k).card).choose (A k).card) ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro U hU I B hAU hBU hdisj hcross
    rw [Finset.card_eq_zero] at hU
    subst hU
    rcases I.eq_empty_or_nonempty with h | ⟨i, hi⟩
    · rw [h, Finset.sum_empty]
      norm_num
    · exact empty_case A B I hcross i hi (Finset.subset_empty.mp (hBU i hi))
  | succ n ih =>
    intro U hU I B hAU hBU hdisj hcross
    by_cases hE : ∃ i ∈ I, B i = ∅
    · obtain ⟨i, hi, hBi⟩ := hE
      exact empty_case A B I hcross i hi hBi
    push Not at hE
    have hne : ∀ i ∈ I, (B i).Nonempty :=
      fun i hi => hE i hi
    have hx : ∀ x ∈ U, ∑ i ∈ I, (if x ∉ A i then
        (1 : ℚ) / (((A i).card + ((B i).erase x).card).choose (A i).card) else 0) ≤ 1 := by
      intro x hxU
      rw [← Finset.sum_filter]
      have hcard : (U.erase x).card = n := by
        rw [Finset.card_erase_of_mem hxU, hU, Nat.add_sub_cancel]
      refine ih (U.erase x) hcard (I.filter (fun i => x ∉ A i)) (fun i => (B i).erase x)
        ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi
        intro y hy
        rw [Finset.mem_erase]
        exact ⟨fun h => hi.2 (by rw [← h]; exact hy), hAU i hi.1 hy⟩
      · intro i hi
        rw [Finset.mem_filter] at hi
        exact Finset.erase_subset_erase x (hBU i hi.1)
      · intro i hi
        rw [Finset.mem_filter] at hi
        exact Finset.disjoint_of_subset_right (Finset.erase_subset x (B i)) (hdisj i hi.1)
      · intro i hi j hj hij
        rw [Finset.mem_filter] at hi hj
        rw [Finset.not_disjoint_iff]
        obtain ⟨y, hyA, hyB⟩ := Finset.not_disjoint_iff.mp (hcross i hi.1 j hj.1 hij)
        exact ⟨y, hyA, Finset.mem_erase.mpr ⟨fun h => hi.2 (by rw [← h]; exact hyA), hyB⟩⟩
    have hsum := Finset.sum_le_sum hx
    rw [Finset.sum_comm] at hsum
    rw [Finset.sum_congr rfl (fun i hi => row_sum U (A i) (B i) (hAU i hi) (hBU i hi)
      (hdisj i hi) (hne i hi))] at hsum
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one, hU] at hsum
    have hpos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by positivity
    by_contra hc
    push Not at hc
    nlinarith

theorem bollobas_pairs {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (A B : ι → Finset V) (a b : ℕ) (hA : ∀ i, (A i).card = a) (hB : ∀ i, (B i).card = b)
    (hdisj : ∀ i, Disjoint (A i) (B i)) (hcross : ∀ i j, i ≠ j → ¬ Disjoint (A i) (B j)) :
    Fintype.card ι ≤ Nat.choose (a + b) a := by
  have h := main A (Fintype.card V) Finset.univ Finset.card_univ Finset.univ B
    (fun i _ => Finset.subset_univ _) (fun i _ => Finset.subset_univ _)
    (fun i _ => hdisj i) (fun i _ j _ hij => hcross i j hij)
  simp only [hA, hB] at h
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hC : (0 : ℚ) < ((a + b).choose a) := by exact_mod_cast Nat.choose_pos (by omega)
  rw [mul_one_div, div_le_one hC] at h
  exact_mod_cast h

end OMA.Bol


namespace OMA.Copies

open SimpleGraph OMA.S_arxiv_2101_00507

/-- The star subgraph of `G` with center `v` and leaf set `s`. -/
def starSub {V : Type*} (G : SimpleGraph V) (v : V) (s : Finset V) : G.Subgraph where
  verts := insert v (s : Set V)
  Adj x y := G.Adj x y ∧ ((x = v ∧ y ∈ s) ∨ (y = v ∧ x ∈ s))
  adj_sub h := h.1
  edge_vert h := by
    rcases h.2 with ⟨h1, _⟩ | ⟨_, hx⟩
    · rw [h1]
      exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ hx
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩

theorem starSub_adj {V : Type*} (G : SimpleGraph V) {v : V} {s : Finset V} {x y : V} :
    (starSub G v s).Adj x y ↔ G.Adj x y ∧ ((x = v ∧ y ∈ s) ∨ (y = v ∧ x ∈ s)) := Iff.rfl

theorem starSub_mem_verts {V : Type*} (G : SimpleGraph V) {v : V} {s : Finset V} {x : V} :
    x ∈ (starSub G v s).verts ↔ x = v ∨ x ∈ s := Iff.rfl

theorem starSub_verts {V : Type*} (G : SimpleGraph V) {v : V} {s : Finset V} :
    (starSub G v s).verts = insert v (s : Set V) := rfl

theorem cases3 : ∀ p : Fin 1 ⊕ Fin 2, p = Sum.inl 0 ∨ p = Sum.inr 0 ∨ p = Sum.inr 1 := by
  decide

theorem card3 : Nat.card (Fin 1 ⊕ Fin 2) = 3 := by
  simp

theorem starSub_iso {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v a b : V) (hab : a ≠ b)
    (hva : G.Adj v a) (hvb : G.Adj v b) :
    Nonempty ((starSub G v {a, b}).coe ≃g completeBipartiteGraph (Fin 1) (Fin 2)) := by
  have hva' : v ≠ a := G.ne_of_adj hva
  have hvb' : v ≠ b := G.ne_of_adj hvb
  have hav' : a ≠ v := hva'.symm
  have hbv' : b ≠ v := hvb'.symm
  have hba : b ≠ a := hab.symm
  have hv : v ∈ (starSub G v {a, b}).verts := (starSub_mem_verts G).mpr (Or.inl rfl)
  have ha : a ∈ (starSub G v {a, b}).verts := (starSub_mem_verts G).mpr (Or.inr (by simp))
  have hb : b ∈ (starSub G v {a, b}).verts := (starSub_mem_verts G).mpr (Or.inr (by simp))
  let f : Fin 1 ⊕ Fin 2 → (starSub G v {a, b}).verts :=
    Sum.elim (fun _ => ⟨v, hv⟩) (fun i => if i = 0 then ⟨a, ha⟩ else ⟨b, hb⟩)
  have f0 : f (Sum.inl 0) = ⟨v, hv⟩ := rfl
  have f1 : f (Sum.inr 0) = ⟨a, ha⟩ := rfl
  have f2 : f (Sum.inr 1) = ⟨b, hb⟩ := rfl
  have hinj : Function.Injective f := by
    intro p q h
    rcases cases3 p with rfl | rfl | rfl <;> rcases cases3 q with rfl | rfl | rfl <;>
      simp_all
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    rcases (starSub_mem_verts G).mp hx with h | hx'
    · exact ⟨Sum.inl 0, Subtype.ext h.symm⟩
    · rw [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with h | h
      · exact ⟨Sum.inr 0, Subtype.ext h.symm⟩
      · exact ⟨Sum.inr 1, Subtype.ext h.symm⟩
  let e : completeBipartiteGraph (Fin 1) (Fin 2) ≃g (starSub G v {a, b}).coe :=
    ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, by
      intro p q
      show (starSub G v {a, b}).Adj (f p) (f q) ↔ _
      rcases cases3 p with rfl | rfl | rfl <;> rcases cases3 q with rfl | rfl | rfl <;>
        simp [f0, f1, f2, starSub_adj, hva, hvb, hva.symm, hvb.symm, hva', hvb', hav', hbv',
          hab, hba]⟩
  exact ⟨e.symm⟩

theorem iso_starSub {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : G.Subgraph)
    (e : S.coe ≃g completeBipartiteGraph (Fin 1) (Fin 2)) :
    ∃ v a b : V, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ S = starSub G v {a, b} := by
  let f := e.symm
  have hS : ∀ p q, S.Adj (f p) (f q) ↔ (completeBipartiteGraph (Fin 1) (Fin 2)).Adj p q :=
    fun p q => f.map_rel_iff
  have hvert : ∀ x ∈ S.verts, ∃ p, ((f p : S.verts) : V) = x := by
    intro x hx
    refine ⟨e ⟨x, hx⟩, ?_⟩
    show ((e.symm (e ⟨x, hx⟩) : S.verts) : V) = x
    rw [RelIso.symm_apply_apply]
  have hne : ∀ p q, p ≠ q → ((f p : S.verts) : V) ≠ f q :=
    fun p q h h' => h (f.injective (Subtype.ext h'))
  have hadj : ∀ p q, (completeBipartiteGraph (Fin 1) (Fin 2)).Adj p q →
      G.Adj (f p) (f q) := fun p q h => S.adj_sub ((hS p q).mpr h)
  have n01 := hne (Sum.inl 0) (Sum.inr 0) (by decide)
  have n02 := hne (Sum.inl 0) (Sum.inr 1) (by decide)
  have n12 := hne (Sum.inr 0) (Sum.inr 1) (by decide)
  have n10 := hne (Sum.inr 0) (Sum.inl 0) (by decide)
  have n20 := hne (Sum.inr 1) (Sum.inl 0) (by decide)
  have n21 := hne (Sum.inr 1) (Sum.inr 0) (by decide)
  have a01 := hadj (Sum.inl 0) (Sum.inr 0) (by simp)
  have a02 := hadj (Sum.inl 0) (Sum.inr 1) (by simp)
  have a10 := hadj (Sum.inr 0) (Sum.inl 0) (by simp)
  have a20 := hadj (Sum.inr 1) (Sum.inl 0) (by simp)
  refine ⟨f (Sum.inl 0), f (Sum.inr 0), f (Sum.inr 1), n12, a01, a02, ?_⟩
  apply SimpleGraph.Subgraph.ext
  · ext x
    rw [starSub_mem_verts, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      obtain ⟨p, rfl⟩ := hvert x hx
      rcases cases3 p with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl) <;> exact (f _).2
  · funext x y
    apply propext
    rw [starSub_adj]
    constructor
    · intro h
      obtain ⟨p, rfl⟩ := hvert x (S.edge_vert h)
      obtain ⟨q, rfl⟩ := hvert y (S.edge_vert h.symm)
      rw [hS] at h
      rcases cases3 p with rfl | rfl | rfl <;> rcases cases3 q with rfl | rfl | rfl <;>
        simp [n01, n02, n12, n10, n20, n21, a01, a02, a10, a20] at h ⊢
    · rintro ⟨-, ⟨rfl, hy⟩ | ⟨rfl, hx⟩⟩
      · rw [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> exact (hS _ _).mpr (by simp)
      · rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact (hS _ _).mpr (by simp)

theorem copies_star {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    OMA.S_arxiv_2101_00507.copies (completeBipartiteGraph (Fin 1) (Fin 2)) G
      = ∑ v, Nat.choose (G.degree v) 2 := by
  classical
  let P : Finset (Σ _ : V, Finset V) :=
    Finset.univ.sigma (fun v => (G.neighborFinset v).powersetCard 2)
  have hP : ∀ p : (Σ _ : V, Finset V), p ∈ P ↔ (∀ y ∈ p.2, G.Adj p.1 y) ∧ p.2.card = 2 := by
    intro p
    rw [Finset.mem_sigma, Finset.mem_powersetCard]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun y hy => by simpa using h1 hy, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun y hy => by simpa using h1 y hy, h2⟩
  have hcard : P.card = ∑ v, Nat.choose (G.degree v) 2 := by
    simp only [P, Finset.card_sigma, Finset.card_powersetCard, card_neighborFinset_eq_degree]
  let φ : (Σ _ : V, Finset V) → G.Subgraph := fun p => starSub G p.1 p.2
  have hmem : ∀ S : G.Subgraph, (S.verts.ncard = Nat.card (Fin 1 ⊕ Fin 2) ∧
      Nonempty (S.coe ≃g completeBipartiteGraph (Fin 1) (Fin 2))) ↔
      S ∈ φ '' (P : Set (Σ _ : V, Finset V)) := by
    intro S
    rw [Set.mem_image]
    constructor
    · rintro ⟨-, ⟨e⟩⟩
      obtain ⟨v, a, b, hab, hva, hvb, rfl⟩ := iso_starSub G S e
      refine ⟨⟨v, {a, b}⟩, ?_, rfl⟩
      rw [Finset.mem_coe, hP]
      refine ⟨?_, Finset.card_pair_eq_two_iff.mpr hab⟩
      intro y hy
      rw [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hva
      · exact hvb
    · rintro ⟨⟨v, s⟩, hp, rfl⟩
      rw [Finset.mem_coe, hP] at hp
      obtain ⟨hs, hs2⟩ := hp
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs2
      have hva : G.Adj v a := hs a (by simp)
      have hvb : G.Adj v b := hs b (by simp)
      refine ⟨?_, starSub_iso G v a b hab hva hvb⟩
      show (starSub G v {a, b}).verts.ncard = _
      rw [starSub_verts, ← Finset.coe_insert, Set.ncard_coe_finset,
        Finset.card_insert_of_notMem, Finset.card_pair_eq_two_iff.mpr hab, card3]
      rw [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact G.ne_of_adj hva h
      · exact G.ne_of_adj hvb h
  have hinj : Set.InjOn φ (P : Set (Σ _ : V, Finset V)) := by
    rintro ⟨v, s⟩ hp ⟨w, t⟩ hq h
    rw [Finset.mem_coe, hP] at hp hq
    change starSub G v s = starSub G w t at h
    obtain ⟨hs, hs2⟩ := hp
    obtain ⟨ht, ht2⟩ := hq
    have hvw : v = w := by
      by_contra hvw
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs2
      have ka : (starSub G w t).Adj v a := by
        rw [← h, starSub_adj]
        exact ⟨hs a (by simp), Or.inl ⟨rfl, by simp⟩⟩
      have kb : (starSub G w t).Adj v b := by
        rw [← h, starSub_adj]
        exact ⟨hs b (by simp), Or.inl ⟨rfl, by simp⟩⟩
      rw [starSub_adj] at ka kb
      have ha : a = w := by
        rcases ka.2 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hvw
        · exact h1
      have hb : b = w := by
        rcases kb.2 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hvw
        · exact h1
      exact hab (ha.trans hb.symm)
    subst hvw
    have hst : s = t := by
      ext y
      have key : ∀ u : Finset V, (∀ z ∈ u, G.Adj v z) →
          ((starSub G v u).Adj v y ↔ y ∈ u) := by
        intro u hu
        rw [starSub_adj]
        constructor
        · rintro ⟨hG, ⟨_, hy⟩ | ⟨h1, _⟩⟩
          · exact hy
          · rw [h1] at hG
            exact (G.irrefl hG).elim
        · intro hy
          exact ⟨hu y hy, Or.inl ⟨rfl, hy⟩⟩
      rw [← key s hs, ← key t ht, h]
    rw [hst]
  have hset : {S : G.Subgraph | S.verts.ncard = Nat.card (Fin 1 ⊕ Fin 2) ∧
      Nonempty (S.coe ≃g completeBipartiteGraph (Fin 1) (Fin 2))} =
      φ '' (P : Set (Σ _ : V, Finset V)) := by
    ext S
    exact hmem S
  rw [OMA.S_arxiv_2101_00507.copies, hset, hinj.ncard_image, Set.ncard_coe_finset, hcard]

end OMA.Copies

namespace OMA.Core

open SimpleGraph OMA.S_arxiv_2101_00507

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem ex_clique (G : SimpleGraph V) (X : Finset V) (s : ℕ)
    (hfree : ∀ t ⊆ X, ¬ G.IsNClique s t)
    (u v : V) (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hsat : ∃ t ⊆ X, (G ⊔ edge u v).IsNClique s t) :
    ∃ Q : Finset V, Q ⊆ X ∧ Q.card + 2 = s ∧ u ∉ Q ∧ v ∉ Q ∧ u ∈ X ∧ v ∈ X ∧
      (∀ x ∈ insert u (insert v Q), ∀ y ∈ insert u (insert v Q), x ≠ y → ¬ G.Adj x y →
        s(x, y) = s(u, v)) := by
  classical
  obtain ⟨t, htX, ht⟩ := hsat
  have hu : u ∈ t := by
    by_contra hu
    apply hfree t htX
    refine ⟨?_, ht.2⟩
    intro x hx y hy hxy
    have := ht.1 hx hy hxy
    simp only [sup_adj, edge_adj] at this
    rcases this with h | ⟨h, -⟩
    · exact h
    · exfalso; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hu hx
      · exact hu hy
  have hv : v ∈ t := by
    by_contra hv
    apply hfree t htX
    refine ⟨?_, ht.2⟩
    intro x hx y hy hxy
    have := ht.1 hx hy hxy
    simp only [sup_adj, edge_adj] at this
    rcases this with h | ⟨h, -⟩
    · exact h
    · exfalso; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hv hy
      · exact hv hx
  have hvm : v ∈ t.erase u := Finset.mem_erase.2 ⟨huv.symm, hv⟩
  refine ⟨(t.erase u).erase v, ?_, ?_, ?_, ?_, htX hu, htX hv, ?_⟩
  · intro x hx
    simp only [Finset.mem_erase] at hx
    exact htX hx.2.2
  · have h2 : 2 ≤ t.card := by
      have := Finset.card_le_card (show ({u, v} : Finset V) ⊆ t by
        intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
      rw [Finset.card_pair huv] at this; exact this
    have h3 := ht.2
    rw [Finset.card_erase_of_mem hvm, Finset.card_erase_of_mem hu]
    omega
  · simp
  · simp
  · intro x hx y hy hxy hn
    have hxt : x ∈ t := by
      simp only [Finset.mem_insert, Finset.mem_erase] at hx
      rcases hx with rfl | rfl | ⟨-, -, h⟩ <;> assumption
    have hyt : y ∈ t := by
      simp only [Finset.mem_insert, Finset.mem_erase] at hy
      rcases hy with rfl | rfl | ⟨-, -, h⟩ <;> assumption
    have := ht.1 hxt hyt hxy
    simp only [sup_adj, edge_adj] at this
    rcases this with h | ⟨h, -⟩
    · exact absurd h hn
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap

theorem card2 {G : SimpleGraph V} (e : Sym2 V) (he : e ∈ Gᶜ.edgeSet) : e.toFinset.card = 2 := by
  induction e using Sym2.ind with
  | h u v =>
    have huv : u ≠ v := by intro h; rw [h] at he; simp at he
    rw [Sym2.toFinset_mk_eq, Finset.card_pair huv]

theorem ehm_rel (G : SimpleGraph V) (X : Finset V) (s : ℕ) (hs : 2 ≤ s)
    (hfree : ∀ t ⊆ X, ¬ G.IsNClique s t)
    (hsat : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → ¬ G.Adj u v →
      ∃ t ⊆ X, (G ⊔ edge u v).IsNClique s t) :
    {e : Sym2 V | e ∈ Gᶜ.edgeSet ∧ ∀ x ∈ e, x ∈ X}.ncard
      ≤ Nat.choose (X.card + 2 - s) 2 := by
  classical
  have hnc : {e : Sym2 V | e ∈ Gᶜ.edgeSet ∧ ∀ x ∈ e, x ∈ X}.ncard =
      (Finset.univ.filter (fun e : Sym2 V => e ∈ Gᶜ.edgeSet ∧ ∀ x ∈ e, x ∈ X)).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp
  rw [hnc]
  set P : Finset (Sym2 V) :=
    Finset.univ.filter (fun e : Sym2 V => e ∈ Gᶜ.edgeSet ∧ ∀ x ∈ e, x ∈ X) with hP
  have hex : ∀ e : P, ∃ Q : Finset V, Q ⊆ X ∧ Q.card + 2 = s ∧ Disjoint Q e.1.toFinset ∧
      e.1.toFinset ⊆ X ∧
      (∀ x ∈ e.1.toFinset ∪ Q, ∀ y ∈ e.1.toFinset ∪ Q, x ≠ y → ¬ G.Adj x y → s(x, y) = e.1) := by
    rintro ⟨e, he⟩
    rw [hP, Finset.mem_filter] at he
    obtain ⟨-, he1, he2⟩ := he
    induction e using Sym2.ind with
    | h u v =>
      have huv : u ≠ v := by
        intro h; rw [h] at he1; simp at he1
      have hnadj : ¬ G.Adj u v := by
        have := he1; simp at this; exact this.2
      have huX := he2 u (Sym2.mem_mk_left _ _)
      have hvX := he2 v (Sym2.mem_mk_right _ _)
      obtain ⟨Q, hQX, hQc, hu, hv, -, -, hcl⟩ :=
        ex_clique G X s hfree u v huv hnadj (hsat u huX v hvX huv hnadj)
      refine ⟨Q, hQX, hQc, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro x hx hx2
        simp only [Sym2.toFinset_mk_eq, Finset.mem_insert, Finset.mem_singleton] at hx2
        rcases hx2 with rfl | rfl <;> contradiction
      · intro x hx
        simp only [Sym2.toFinset_mk_eq, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · intro x hx y hy hxy hn
        apply hcl x _ y _ hxy hn
        · simpa [Sym2.toFinset_mk_eq, or_assoc] using hx
        · simpa [Sym2.toFinset_mk_eq, or_assoc] using hy
  choose Q hQX hQc hQd heX hQcl using hex
  by_cases hemp : P = ∅
  · rw [hemp]; simp
  have hP2 : ∀ e : P, e.1.toFinset.card = 2 := fun e =>
    card2 e.1 (Finset.mem_filter.1 e.2).2.1
  obtain ⟨e0, he0⟩ := Finset.nonempty_iff_ne_empty.2 hemp
  have hbig : s ≤ X.card := by
    have hdis : Disjoint (e0.toFinset) (Q ⟨e0, he0⟩) := (hQd ⟨e0, he0⟩).symm
    have hsub : e0.toFinset ∪ Q ⟨e0, he0⟩ ⊆ X := Finset.union_subset (heX ⟨e0, he0⟩) (hQX _)
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis] at this
    have h2 := hP2 ⟨e0, he0⟩
    have := hQc ⟨e0, he0⟩
    simp only at h2
    omega
  have key := OMA.Bol.bollobas_pairs (V := V) (ι := P)
    (fun e => e.1.toFinset) (fun e => X \ (e.1.toFinset ∪ Q e)) 2 (X.card - s)
    ?_ ?_ ?_ ?_
  · have : X.card + 2 - s = 2 + (X.card - s) := by omega
    rw [this]
    simpa using key
  · intro e
    exact hP2 e
  · intro e
    rw [Finset.card_sdiff_of_subset (Finset.union_subset (heX e) (hQX e)),
      Finset.card_union_of_disjoint (hQd e).symm]
    have h2 := hP2 e
    have := hQc e
    omega
  · intro e
    rw [Finset.disjoint_left]
    intro x hx hx2
    simp at hx2
    exact hx2.2.1 (by simpa using hx)
  · intro i j hij hdis
    apply hij
    have hi1 := (Finset.mem_filter.1 i.2).2.1
    have hiX := (Finset.mem_filter.1 i.2).2.2
    have hsubset : i.1.toFinset ⊆ j.1.toFinset ∪ Q j := by
      intro x hx
      by_contra hxn
      have hxX : x ∈ X := hiX x (by simpa using hx)
      exact Finset.disjoint_left.1 hdis hx (by simp [hxX, hxn])
    obtain ⟨e, he⟩ := i
    induction e using Sym2.ind with
    | h u v =>
      have hadj : (Gᶜ).Adj u v := hi1
      rw [compl_adj] at hadj
      apply Subtype.ext
      have hu : u ∈ s(u, v).toFinset := by simp [Sym2.toFinset_mk_eq]
      have hv : v ∈ s(u, v).toFinset := by simp [Sym2.toFinset_mk_eq]
      exact hQcl j u (hsubset hu)
        v (hsubset hv) hadj.1 hadj.2

/-- the pair `e` (a non-edge) is good for the vertex `v` -/
def Good (G : SimpleGraph V) (s : ℕ) (e : Sym2 V) (v : V) : Prop :=
  e ∈ Gᶜ.edgeSet ∧ (∀ x ∈ e, G.Adj v x) ∧
    ∃ C : Finset V, C.card + 3 = s ∧ G.IsClique (C : Set V) ∧
      ∀ c ∈ C, G.Adj v c ∧ ∀ x ∈ e, G.Adj x c

theorem claim1 (G : SimpleGraph V) (s : ℕ) (hsat : KSaturated G s) (hs : 3 ≤ s)
    (e : Sym2 V) (he : e ∈ Gᶜ.edgeSet) :
    s - 2 ≤ {v | Good G s e v}.ncard := by
  classical
  induction e using Sym2.ind with
  | h u v =>
    have hadj : (Gᶜ).Adj u v := he
    rw [compl_adj] at hadj
    have hfree : ∀ t ⊆ (Finset.univ : Finset V), ¬ G.IsNClique s t := fun t _ => hsat.1 t
    have hnc : ∃ t ⊆ (Finset.univ : Finset V), (G ⊔ edge u v).IsNClique s t := by
      have := hsat.2 u v hadj.1 hadj.2
      unfold CliqueFree at this
      push Not at this
      obtain ⟨t, ht⟩ := this
      exact ⟨t, Finset.subset_univ _, ht⟩
    obtain ⟨Q, -, hQc, huQ, hvQ, -, -, hcl⟩ := ex_clique G Finset.univ s hfree u v hadj.1 hadj.2 hnc
    have hQuv : ∀ q ∈ Q, G.Adj u q ∧ G.Adj v q := by
      intro q hq
      constructor
      · by_contra hn
        have hqu : q ≠ u := fun h => huQ (h ▸ hq)
        have := hcl u (by simp) q (by simp [hq]) (Ne.symm hqu) hn
        rcases Sym2.eq_iff.1 this with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact hvQ (h2 ▸ hq)
        · exact hadj.1 h1
      · by_contra hn
        have hqv : q ≠ v := fun h => hvQ (h ▸ hq)
        have := hcl v (by simp) q (by simp [hq]) (Ne.symm hqv) hn
        rcases Sym2.eq_iff.1 this with ⟨-, h2⟩ | ⟨-, h2⟩
        · exact hqv h2
        · exact huQ (h2 ▸ hq)
    have hQcl : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → G.Adj q q' := by
      intro q hq q' hq' hne
      by_contra hn
      have := hcl q (by simp [hq]) q' (by simp [hq']) hne hn
      rcases Sym2.eq_iff.1 this with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact huQ (h1 ▸ hq)
      · exact hvQ (h1 ▸ hq)
    have hsub : (Q : Set V) ⊆ {w | Good G s s(u, v) w} := by
      intro q hq
      rw [Finset.mem_coe] at hq
      refine ⟨he, ?_, Q.erase q, ?_, ?_, ?_⟩
      · intro x hx
        rcases Sym2.mem_iff.1 hx with rfl | rfl
        · exact ((hQuv q hq).1).symm
        · exact ((hQuv q hq).2).symm
      · rw [Finset.card_erase_of_mem hq]; omega
      · intro a ha b hb hab
        simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at ha hb
        exact hQcl a ha.1 b hb.1 hab
      · intro c hc
        have hcq := Finset.mem_erase.1 hc
        refine ⟨hQcl q hq c hcq.2 (Ne.symm hcq.1), ?_⟩
        intro x hx
        rcases Sym2.mem_iff.1 hx with rfl | rfl
        · exact (hQuv c hcq.2).1
        · exact (hQuv c hcq.2).2
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at this
    omega

theorem good_subset_pairs (G : SimpleGraph V) (s : ℕ) (hs : 3 ≤ s) (hfree : G.CliqueFree s)
    (v : V) (H : SimpleGraph V) (hN : ∀ x y, H.Adj x y → G.Adj v x ∧ G.Adj v y)
    (hG : ∀ x y, G.Adj v x → G.Adj v y → G.Adj x y → H.Adj x y)
    (hH : ∀ t : Finset V, (∀ x ∈ t, G.Adj v x) → ¬ H.IsNClique (s - 1) t)
    (e : Sym2 V) (he : Good G s e v) : e ∈ Hᶜ.edgeSet := by
  classical
  obtain ⟨he1, he2, C, hC, hCcl, hCv⟩ := he
  induction e using Sym2.ind with
  | h x y =>
    have hxy : (Gᶜ).Adj x y := he1
    rw [compl_adj] at hxy
    have hvx := he2 x (Sym2.mem_mk_left _ _)
    have hvy := he2 y (Sym2.mem_mk_right _ _)
    show (Hᶜ).Adj x y
    rw [compl_adj]
    refine ⟨hxy.1, fun hH' => ?_⟩
    apply hH (insert x (insert y C))
    · intro z hz
      simp only [Finset.mem_insert] at hz
      rcases hz with rfl | rfl | hz
      · exact hvx
      · exact hvy
      · exact (hCv z hz).1
    · have hxC : x ∉ C := fun h => by have := hCv x h; exact G.loopless.irrefl x (this.2 x (Sym2.mem_mk_left _ _))
      have hyC : y ∉ C := fun h => by have := hCv y h; exact G.loopless.irrefl y (this.2 y (Sym2.mem_mk_right _ _))
      have hxyC : y ∉ C := hyC
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        have hCv' : ∀ c ∈ C, G.Adj v c := fun c hc => (hCv c hc).1
        have hCx : ∀ c ∈ C, G.Adj x c := fun c hc => (hCv c hc).2 x (Sym2.mem_mk_left _ _)
        have hCy : ∀ c ∈ C, G.Adj y c := fun c hc => (hCv c hc).2 y (Sym2.mem_mk_right _ _)
        rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
        · exact absurd rfl hab
        · exact hH'
        · exact hG _ _ hvx (hCv' b hb) (hCx b hb)
        · exact hH'.symm
        · exact absurd rfl hab
        · exact hG _ _ hvy (hCv' b hb) (hCy b hb)
        · exact (hG _ _ hvx (hCv' a ha) (hCx a ha)).symm
        · exact (hG _ _ hvy (hCv' a ha) (hCy a ha)).symm
        · exact hG _ _ (hCv' a ha) (hCv' b hb) (hCcl ha hb hab)
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hyC]
        · omega
        · simp only [Finset.mem_insert, not_or]
          exact ⟨hxy.1, hxC⟩

theorem claim2 (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) (hs : 3 ≤ s)
    (hfree : G.CliqueFree s) (v : V) :
    {e | Good G s e v}.ncard ≤ Nat.choose (G.degree v + 3 - s) 2 := by
  classical
  set N := G.neighborFinset v with hN
  let S : Set (SimpleGraph V) := {H | (∀ x y, H.Adj x y → G.Adj v x ∧ G.Adj v y) ∧
    (∀ x y, G.Adj v x → G.Adj v y → G.Adj x y → H.Adj x y) ∧
    ∀ t : Finset V, (∀ x ∈ t, G.Adj v x) → ¬ H.IsNClique (s - 1) t}
  let H0 : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ G.Adj v x ∧ G.Adj v y
      symm := ⟨fun x y h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hH0 : H0 ∈ S := by
    refine ⟨fun x y h => ⟨h.2.1, h.2.2⟩, fun x y hx hy hxy => ⟨hxy, hx, hy⟩, ?_⟩
    intro t ht hcl
    apply hfree (insert v t)
    have hvt : v ∉ t := fun h => G.loopless.irrefl v (ht v h)
    refine ⟨?_, ?_⟩
    · rw [Finset.coe_insert, SimpleGraph.isClique_insert]
      refine ⟨?_, fun b hb _ => ht b hb⟩
      intro a ha b hb hab
      exact (hcl.1 ha hb hab).1
    · rw [Finset.card_insert_of_notMem hvt, hcl.2]; omega
  obtain ⟨H', hH'⟩ := Set.Finite.exists_maximal (Set.toFinite S) ⟨H0, hH0⟩
  obtain ⟨⟨hi, hii, hiii⟩, hmax⟩ := hH'
  have hX : ∀ x ∈ N, G.Adj v x := fun x hx => by simpa [hN] using hx
  have key := ehm_rel H' N (s - 1) (by omega)
    (fun t ht => hiii t (fun x hx => hX x (ht hx)))
    (by
      intro u hu w hw huw hnadj
      by_contra hcon
      push Not at hcon
      have hmem : H' ⊔ edge u w ∈ S := by
        refine ⟨?_, ?_, ?_⟩
        · intro x y hxy
          simp only [sup_adj, edge_adj] at hxy
          rcases hxy with h | ⟨h, -⟩
          · exact hi x y h
          · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hX _ hu, hX _ hw⟩
            · exact ⟨hX _ hw, hX _ hu⟩
        · intro x y hx hy hxy
          exact Or.inl (hii x y hx hy hxy)
        · intro t ht hcl
          exact hcon t (fun x hx => by
            have := ht x hx; simpa [hN] using this) hcl
      have := hmax hmem le_sup_left
      apply hnadj
      exact this (by simp [edge_adj, huw])
    )
  have hdeg : N.card = G.degree v := by simp [hN]
  have hle : {e | Good G s e v}.ncard ≤
      {e : Sym2 V | e ∈ H'ᶜ.edgeSet ∧ ∀ x ∈ e, x ∈ N}.ncard := by
    apply Set.ncard_le_ncard _ (Set.toFinite _)
    intro e he
    refine ⟨good_subset_pairs G s hs hfree v H' hi hii hiii e he, ?_⟩
    intro x hx
    simpa [hN] using he.2.1 x hx
  have e1 : N.card + 2 - (s - 1) = G.degree v + 3 - s := by omega
  rw [e1] at key
  exact hle.trans key

theorem two_choose (m : ℕ) : (2 * Nat.choose m 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linarith

theorem poly_bound (d s : ℕ) :
    2 * (Nat.choose (d + 3 - s) 2 : ℤ) ≤ ((d : ℤ) + 3 - s) * ((d : ℤ) + 2 - s) := by
  by_cases h : s ≤ d + 3
  · rw [two_choose]
    have : ((d + 3 - s : ℕ) : ℤ) = (d : ℤ) + 3 - s := by omega
    rw [this]; nlinarith
  · have : d + 3 - s = 0 := by omega
    rw [this]
    have h1 : (d : ℤ) + 3 - s ≤ -1 := by omega
    have h2 : (d : ℤ) + 2 - s ≤ -2 := by omega
    simp only [Nat.choose_zero_succ, Nat.cast_zero, mul_zero]
    nlinarith

theorem alg (Sd Sq mb n s : ℤ) (hs : 4 ≤ s)
    (H1 : (s - 2) * (2 * mb) ≤ Sq - (2 * s - 5) * Sd + n * (s - 3) * (s - 2))
    (H2 : Sd + 2 * mb = n * (n - 1)) (H3 : 2 * mb ≤ (n + 2 - s) * (n + 1 - s)) :
    (s - 2) * ((n - 1) * (n - 2)) + (n - s + 2) * (s - 2) * (s - 3) ≤ Sq - Sd := by
  have hSd : Sd = n * (n - 1) - 2 * mb := by linarith
  subst hSd
  nlinarith [mul_nonneg (show (0:ℤ) ≤ s - 4 by linarith) (sub_nonneg.2 H3)]

set_option maxHeartbeats 2000000 in
theorem sum_bound (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) (hs : 4 ≤ s)
    (hsat : KSaturated G s) (hn : s ≤ Fintype.card V) :
    (s - 2) * Nat.choose (Fintype.card V - 1) 2 + (Fintype.card V - s + 2) * Nat.choose (s - 2) 2
      ≤ ∑ v, Nat.choose (G.degree v) 2 := by
  classical
  set n := Fintype.card V with hnn
  set A : Finset (Sym2 V) := Gᶜ.edgeFinset with hA
  -- edge counts
  have hm : G.edgeFinset.card + A.card = Nat.choose n 2 := by
    rw [← SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hA]
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext e
      induction e using Sym2.ind with
      | h x y =>
        by_cases hxy : x = y
        · simp [hxy]
        · simp [hxy]; tauto
    · rw [Finset.disjoint_left]
      intro e he he'
      induction e using Sym2.ind with
      | h x y => simp at he he'; tauto
  have hdeg : ∑ v, G.degree v = 2 * G.edgeFinset.card := SimpleGraph.sum_degrees_eq_twice_card_edges G
  -- Erdos-Hajnal-Moon
  have hehm : A.card ≤ Nat.choose (n + 2 - s) 2 := by
    have := ehm_rel G Finset.univ s (by omega) (fun t _ => hsat.1 t) (by
      intro u _ w _ huw hnadj
      have := hsat.2 u w huw hnadj
      unfold CliqueFree at this
      push Not at this
      obtain ⟨t, ht⟩ := this
      exact ⟨t, Finset.subset_univ _, ht⟩)
    have hset : {e : Sym2 V | e ∈ Gᶜ.edgeSet ∧ ∀ x ∈ e, x ∈ (Finset.univ : Finset V)} =
        (A : Set (Sym2 V)) := by
      ext e; simp [hA]
    rw [hset, Set.ncard_coe_finset] at this
    simpa using this
  -- double counting
  have hdc : (s - 2) * A.card ≤ ∑ v, Nat.choose (G.degree v + 3 - s) 2 := by
    have h1 : ∑ e ∈ A, ((Finset.univ : Finset V).filter (fun v => Good G s e v)).card =
        ∑ v ∈ (Finset.univ : Finset V), (A.filter (fun e => Good G s e v)).card := by
      exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun e v => Good G s e v)
    have h2 : (s - 2) * A.card ≤ ∑ e ∈ A, ((Finset.univ : Finset V).filter
        (fun v => Good G s e v)).card := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro e he
      have := claim1 G s hsat (by omega) e (by simpa [hA] using he)
      have h3 : {v | Good G s e v}.ncard = ((Finset.univ : Finset V).filter
          (fun v => Good G s e v)).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext; simp
      omega
    refine h2.trans (h1 ▸ ?_)
    apply Finset.sum_le_sum
    intro v _
    have h3 := claim2 G s (by omega) hsat.1 v
    have h4 : (A.filter (fun e => Good G s e v)).card ≤ {e | Good G s e v}.ncard := by
      rw [← Set.ncard_coe_finset]
      apply Set.ncard_le_ncard _ (Set.toFinite _)
      intro e he
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at he
      exact he.2
    omega
  -- arithmetic
  obtain ⟨k, hk⟩ : ∃ k, n = s + k := ⟨n - s, by omega⟩
  have hSd : ∑ v, (G.degree v : ℤ) = 2 * (G.edgeFinset.card : ℤ) := by exact_mod_cast hdeg
  have hsum2 : ∑ v, (2 * Nat.choose (G.degree v) 2 : ℤ) =
      ∑ v, ((G.degree v : ℤ) ^ 2) - ∑ v, (G.degree v : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [two_choose]; ring
  have hsumpoly : ∑ v, (((G.degree v : ℤ) + 3 - s) * ((G.degree v : ℤ) + 2 - s)) =
      ∑ v, ((G.degree v : ℤ) ^ 2) - (2 * s - 5) * ∑ v, (G.degree v : ℤ) + n * (s - 3) * (s - 2) := by
    have : ∀ v, ((G.degree v : ℤ) + 3 - s) * ((G.degree v : ℤ) + 2 - s) =
        (G.degree v : ℤ) ^ 2 - (2 * s - 5) * (G.degree v : ℤ) + (s - 3) * (s - 2) := fun v => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hnn]; ring
  have H1 : ((s : ℤ) - 2) * (2 * (A.card : ℤ)) ≤
      ∑ v, ((G.degree v : ℤ) ^ 2) - (2 * s - 5) * ∑ v, (G.degree v : ℤ) + n * (s - 3) * (s - 2) := by
    rw [← hsumpoly]
    have h5 : ((s - 2 : ℕ) : ℤ) * (A.card : ℤ) ≤ ((∑ v, Nat.choose (G.degree v + 3 - s) 2 : ℕ) : ℤ) := by
      exact_mod_cast hdc
    have h6 : ((∑ v, Nat.choose (G.degree v + 3 - s) 2 : ℕ) : ℤ) * 2 ≤
        ∑ v, (((G.degree v : ℤ) + 3 - s) * ((G.degree v : ℤ) + 2 - s)) := by
      push_cast
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro v _
      have := poly_bound (G.degree v) s
      linarith
    have h7 : ((s - 2 : ℕ) : ℤ) = (s : ℤ) - 2 := by omega
    rw [h7] at h5
    nlinarith
  have H2 : ∑ v, (G.degree v : ℤ) + 2 * (A.card : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    have h8 : (2 * Nat.choose n 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := two_choose n
    have h9 : ((G.edgeFinset.card + A.card : ℕ) : ℤ) = (Nat.choose n 2 : ℕ) := by rw [hm]
    push_cast at h9
    linarith
  have H3 : 2 * (A.card : ℤ) ≤ ((n : ℤ) + 2 - s) * ((n : ℤ) + 1 - s) := by
    have h10 : (2 * Nat.choose (n + 2 - s) 2 : ℤ) = ((n + 2 - s : ℕ) : ℤ) * (((n + 2 - s : ℕ) : ℤ) - 1) :=
      two_choose _
    have h11 : ((n + 2 - s : ℕ) : ℤ) = (n : ℤ) + 2 - s := by omega
    rw [h11] at h10
    have : (A.card : ℤ) ≤ (Nat.choose (n + 2 - s) 2 : ℕ) := by exact_mod_cast hehm
    nlinarith
  have hfin := alg _ _ _ (n : ℤ) (s : ℤ) (by exact_mod_cast hs) (by simpa using H1) H2 H3
  have hΔ : (2 * ((∑ v, Nat.choose (G.degree v) 2 : ℕ) : ℤ)) =
      ∑ v, ((G.degree v : ℤ) ^ 2) - ∑ v, (G.degree v : ℤ) := by
    rw [← hsum2]; push_cast; rw [Finset.mul_sum]
  have hT : (2 * (((s - 2) * Nat.choose (n - 1) 2 + (n - s + 2) * Nat.choose (s - 2) 2 : ℕ) : ℤ)) =
      ((s : ℤ) - 2) * (((n : ℤ) - 1) * ((n : ℤ) - 2)) + ((n : ℤ) - s + 2) * ((s : ℤ) - 2) * ((s : ℤ) - 3) := by
    have a1 := two_choose (n - 1)
    have a2 := two_choose (s - 2)
    have b1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have b2 : ((s - 2 : ℕ) : ℤ) = (s : ℤ) - 2 := by omega
    have b3 : ((n - s + 2 : ℕ) : ℤ) = (n : ℤ) - s + 2 := by omega
    rw [b1] at a1
    rw [b2] at a2
    push_cast [b1, b2, b3]
    generalize (Nat.choose (n - 1) 2 : ℤ) = c1 at a1 ⊢
    generalize (Nat.choose (s - 2) 2 : ℤ) = c2 at a2 ⊢
    calc 2 * (((s : ℤ) - 2) * c1 + ((n : ℤ) - s + 2) * c2)
        = ((s : ℤ) - 2) * (2 * c1) + ((n : ℤ) - s + 2) * (2 * c2) := by ring
      _ = _ := by rw [a1, a2]; ring
  have : (2 * (((s - 2) * Nat.choose (n - 1) 2 + (n - s + 2) * Nat.choose (s - 2) 2 : ℕ) : ℤ)) ≤
      2 * ((∑ v, Nat.choose (G.degree v) 2 : ℕ) : ℤ) := by
    rw [hT, hΔ]; exact hfin
  have h12 : ((s - 2) * Nat.choose (n - 1) 2 + (n - s + 2) * Nat.choose (s - 2) 2 : ℕ) ≤
      ∑ v, Nat.choose (G.degree v) 2 := by exact_mod_cast (by linarith : (((s - 2) * Nat.choose (n - 1) 2 + (n - s + 2) * Nat.choose (s - 2) 2 : ℕ) : ℤ) ≤ ((∑ v, Nat.choose (G.degree v) 2 : ℕ) : ℤ))
  exact h12

/-- the extremal graph: a complete graph on the first `s - 2` vertices joined to an independent
set of the remaining vertices -/
def G0 (n s : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u : ℕ) < s - 2 ∨ (v : ℕ) < s - 2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem G0_sat (n s : ℕ) (hs : 4 ≤ s) (hsn : s ≤ n) : KSaturated (G0 n s) s := by
  classical
  have hlo : (Finset.univ.filter (fun v : Fin n => (v : ℕ) < s - 2)).card = s - 2 := by
    rw [Fin.card_filter_val_lt]; omega
  refine ⟨?_, ?_⟩
  · intro t ht
    have hc := ht.2
    have h1 : (t.filter (fun v : Fin n => (v : ℕ) < s - 2)).card ≤ s - 2 := by
      have hh : (t.filter (fun v : Fin n => (v : ℕ) < s - 2)).card ≤
          (Finset.univ.filter (fun v : Fin n => (v : ℕ) < s - 2)).card := by
        apply Finset.card_le_card
        intro v hv
        simp only [Finset.mem_filter] at hv ⊢
        exact ⟨Finset.mem_univ _, hv.2⟩
      omega
    have h2 : (t.filter (fun v : Fin n => ¬ (v : ℕ) < s - 2)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      by_contra hab
      have := ht.1 ha.1 hb.1 hab
      rcases this.2 with h | h
      · exact ha.2 h
      · exact hb.2 h
    have h3 := Finset.card_filter_add_card_filter_not (s := t) (fun v : Fin n => (v : ℕ) < s - 2)
    omega
  · intro u v huv hnadj hfree
    have hu : ¬ (u : ℕ) < s - 2 := fun h => hnadj ⟨huv, Or.inl h⟩
    have hv : ¬ (v : ℕ) < s - 2 := fun h => hnadj ⟨huv, Or.inr h⟩
    refine hfree (Finset.univ.filter (fun w : Fin n => (w : ℕ) < s - 2) ∪ {u, v}) ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_union, Set.mem_union, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_setOf_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      simp only [sup_adj, edge_adj, G0]
      rcases ha with ha | rfl | rfl <;> rcases hb with hb | rfl | rfl
      · exact Or.inl ⟨hab, Or.inl ha⟩
      · exact Or.inl ⟨hab, Or.inl ha⟩
      · exact Or.inl ⟨hab, Or.inl ha⟩
      · exact Or.inl ⟨hab, Or.inr hb⟩
      · exact absurd rfl hab
      · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩
      · exact Or.inl ⟨hab, Or.inr hb⟩
      · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hab⟩
      · exact absurd rfl hab
    · rw [Finset.card_union_of_disjoint, hlo, Finset.card_pair huv]
      · omega
      · rw [Finset.disjoint_left]
        intro a ha ha'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at ha ha'
        rcases ha' with rfl | rfl <;> contradiction

theorem G0_sum (n s : ℕ) (hs : 4 ≤ s) (hsn : s ≤ n) [DecidableRel (G0 n s).Adj] :
    ∑ v, Nat.choose ((G0 n s).degree v) 2 =
      (s - 2) * Nat.choose (n - 1) 2 + (n - s + 2) * Nat.choose (s - 2) 2 := by
  classical
  have hdeg : ∀ u : Fin n, (G0 n s).degree u =
      if (u : ℕ) < s - 2 then n - 1 else s - 2 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hu : (u : ℕ) < s - 2
    · rw [if_pos hu]
      have : (G0 n s).neighborFinset u = Finset.univ.erase u := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · intro h; exact fun hw => h.1 hw.symm
        · intro h; exact ⟨fun hw => h hw.symm, Or.inl hu⟩
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    · rw [if_neg hu]
      have : (G0 n s).neighborFinset u = Finset.univ.filter (fun w : Fin n => (w : ℕ) < s - 2) := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; rcases h.2 with h | h
          · exact absurd h hu
          · exact h
        · intro h; exact ⟨fun hw => hu (hw ▸ h), Or.inr h⟩
      rw [this, Fin.card_filter_val_lt]; omega
  simp only [hdeg]
  rw [Fin.sum_univ_eq_sum_range (fun i => Nat.choose (if i < s - 2 then n - 1 else s - 2) 2) n]
  have hsr := Finset.sum_range_add (fun i => Nat.choose (if i < s - 2 then n - 1 else s - 2) 2)
    (s - 2) (n - s + 2)
  rw [show s - 2 + (n - s + 2) = n by omega] at hsr
  rw [hsr]
  have e1 : ∑ i ∈ Finset.range (s - 2), Nat.choose (if i < s - 2 then n - 1 else s - 2) 2 =
      (s - 2) * Nat.choose (n - 1) 2 := by
    rw [Finset.sum_congr rfl (fun i hi => by rw [if_pos (Finset.mem_range.1 hi)])]
    simp
  have e2 : ∑ i ∈ Finset.range (n - s + 2),
      Nat.choose (if s - 2 + i < s - 2 then n - 1 else s - 2) 2 =
      (n - s + 2) * Nat.choose (s - 2) 2 := by
    rw [Finset.sum_congr rfl (fun i _ => by rw [if_neg (by omega)])]
    simp
  rw [e1, e2]

end OMA.Core

open OMA.Core OMA.S_arxiv_2101_00507 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_00507.main := by
  intro n s hs hsn
  classical
  constructor
  · refine ⟨G0 n s, G0_sat n s hs hsn, ?_⟩
    rw [OMA.Copies.copies_star]
    exact G0_sum n s hs hsn
  · rintro N ⟨G, hG, rfl⟩
    rw [OMA.Copies.copies_star]
    have := sum_bound G s hs hG (by simpa using hsn)
    simpa using this
