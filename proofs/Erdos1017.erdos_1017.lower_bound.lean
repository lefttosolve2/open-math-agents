import FormalConjectures.ErdosProblems.«1017»
import Mathlib

def OMA.answer : ℕ → ℕ → ℕ := fun n k =>
  let a := n / 2; let q := n - a; let p := q / 2
  if k ≤ q * a + p * (q - p) then 2 * (q * a) - k else 1

open Finset SimpleGraph

private lemma card_cross {V : Type*} [DecidableEq V] (S T : Finset V) (h : Disjoint S T) :
    ((S ×ˢ T).image Sym2.mk.uncurry).card = S.card * T.card := by
  rw [card_image_of_injOn, card_product]
  rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' heq
  simp only [coe_product, Set.mem_prod, mem_coe] at hab hab'
  rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd hab.1 (disjoint_right.1 h hab'.2)

theorem OMA.solution : Erdos1017.erdos_1017.lower_bound.answer = OMA.answer →
    type_of% @Erdos1017.erdos_1017.lower_bound := by
  classical
  intro h; rw [h]; intro n k hk hnk
  have le_f {t} (E : Finset (Sym2 (Fin n))) (hE : ∀ e ∈ E, ¬ e.IsDiag) (hEc : E.card = k)
      (hP : ∀ P, (fromEdgeSet (E : Set (Sym2 (Fin n)))).IsCliqueEdgePartition P → t ≤ P.card) :
      t ≤ Erdos1017.f n k := by
    have hG : (fromEdgeSet (E : Set (Sym2 (Fin n)))).edgeSet.ncard = k := by
      rw [edgeSet_fromEdgeSet, show (E : Set (Sym2 (Fin n))) \ Sym2.diagSet = E by
        ext e; simp only [Set.mem_sdiff, mem_coe, Sym2.mem_diagSet]; exact ⟨And.left, fun he => ⟨he, hE e he⟩⟩,
        Set.ncard_coe_finset, hEc]
    obtain ⟨P, hP', hle⟩ := Erdos1017.partition_card_le_f n k _ hG
    exact (hP P hP').trans hle
  dsimp only [OMA.answer]; split_ifs with hif
  · set a := n / 2; set q := n - a; set p := q / 2
    have hka : q * a ≤ k := by
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have : q = m ∧ a = m := ⟨by omega, by omega⟩; nlinarith
      · have : q = m + 1 ∧ a = m := ⟨by omega, by omega⟩; nlinarith
    let c (v : Fin n) : Fin 3 := if v.1 < p then 0 else if v.1 < q then 1 else 2
    let A := univ.filter fun v : Fin n => v.1 < q
    let C2 := univ.filter fun v : Fin n => q ≤ v.1
    let C0 := univ.filter fun v : Fin n => v.1 < p
    let C1 := univ.filter fun v : Fin n => p ≤ v.1 ∧ v.1 < q
    have hcard_lt (m : ℕ) (hm : m ≤ n) : (univ.filter fun v : Fin n => v.1 < m).card = m := by
      rw [show univ.filter (fun v : Fin n => v.1 < m) = univ.image (fun x : Fin m => (⟨x.1, by omega⟩ : Fin n)) by
        ext v; simp [Fin.ext_iff]; exact ⟨fun hv => ⟨⟨v.1, hv⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩,
        card_image_of_injective _ fun x y h => Fin.ext (by simpa using h)]
      simp
    have hA : A.card = q := hcard_lt q (by omega)
    have hC0 : C0.card = p := hcard_lt p (by omega)
    have hC2 : C2.card = a := by
      have : C2 = Aᶜ := by ext v; simp [C2, A]
      rw [this, card_compl, hA, Fintype.card_fin]; omega
    have hC1 : C1.card = q - p := by
      have : C1 = A \ C0 := by ext v; simp [C1, A, C0]; omega
      rw [this, card_sdiff_of_subset (fun v hv => by simp [A, C0] at hv ⊢; omega), hA, hC0]
    let B := (A ×ˢ C2).image Sym2.mk.uncurry
    let X0 := (C0 ×ˢ C1).image Sym2.mk.uncurry
    have hBc : B.card = q * a := by rw [card_cross A C2 (disjoint_filter.2 fun _ _ h1 h2 => by omega), hA, hC2]
    have hX0c : X0.card = p * (q - p) := by rw [card_cross C0 C1 (disjoint_filter.2 fun _ _ h1 h2 => by omega), hC0, hC1]
    have hdisj : Disjoint B X0 := disjoint_left.2 fun e hB hX => by
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.1 hB; obtain ⟨⟨u', v'⟩, huv', heq⟩ := mem_image.1 hX
      simp only [mem_product, mem_filter, mem_univ, true_and, A, C2, C0, C1] at huv huv'
      rcases Sym2.eq_iff.1 (show s(u', v') = s(u, v) from heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    obtain ⟨E, hBE, hET, hEc⟩ := exists_subsuperset_card_eq (subset_union_left (s₁ := B) (s₂ := X0))
      (hBc ▸ hka) (by rw [card_union_of_disjoint hdisj, hBc, hX0c]; exact hif)
    have hcol (u v : Fin n) (he : s(u, v) ∈ E) : c u ≠ c v := by
      rcases mem_union.1 (hET he) with h | h <;>
        (obtain ⟨⟨u', v'⟩, huv', heq⟩ := mem_image.1 h
         simp only [mem_product, mem_filter, mem_univ, true_and, A, C2, C0, C1] at huv'
         rcases Sym2.eq_iff.1 (show s(u', v') = s(u, v) from heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp [c] <;> split_ifs <;> first | omega | decide)
    refine le_f E (fun e he => by induction e using Sym2.ind with | h u v => exact fun hd => hcol u v he (congrArg c (Sym2.mk_isDiag_iff.1 hd))) hEc fun P hP => ?_
    let G := fromEdgeSet (E : Set (Sym2 (Fin n)))
    have hadj (u v : Fin n) : G.Adj u v ↔ s(u, v) ∈ E :=
      (fromEdgeSet_adj _).trans ⟨And.left, fun he => ⟨he, fun h => hcol u v he (congrArg c h)⟩⟩
    have hinj s (hs : s ∈ P) : Set.InjOn c (s : Set (Fin n)) := fun u hu v hv huv =>
      by_contra fun hne => hcol u v ((hadj u v).1 ((hP.1 s hs).2 hu hv hne)) huv
    have h1 : E ⊆ P.biUnion fun s => s.offDiag.image Sym2.mk.uncurry := fun e he => by
      induction e using Sym2.ind with | h u v =>
        obtain ⟨s, ⟨hs, hu, hv⟩, _⟩ := hP.2 u v ((hadj u v).2 he)
        exact mem_biUnion.2 ⟨s, hs, mem_image.2 ⟨(u, v), mem_offDiag.2 ⟨hu, hv, ((hadj u v).2 he).ne⟩, rfl⟩⟩
    have h2 : E.card ≤ ∑ s ∈ P, (1 + 2 * if s.card = 3 then 1 else 0) :=
      (card_le_card h1).trans <| card_biUnion_le.trans <| sum_le_sum fun s hs => by
        have hle : s.card ≤ 3 := by simpa using card_le_card_of_injOn c (fun _ _ => mem_univ _) (hinj s hs)
        have hge := (hP.1 s hs).1
        calc (s.offDiag.image Sym2.mk.uncurry).card = s.card.choose 2 := Sym2.card_image_offDiag s
          _ ≤ _ := by interval_cases s.card <;> simp
    have h3 : (P.filter fun s => s.card = 3).card ≤ (E \ B).card := by
      refine card_le_card_of_forall_subsingleton (fun s e => ∀ v ∈ e, v ∈ s) (fun s hs => ?_) (fun e he s1 hs1 s2 hs2 => ?_)
      · rw [mem_filter] at hs
        have himg : s.image c = univ := eq_univ_of_card _ (by rw [card_image_of_injOn (hinj s hs.1), hs.2]; rfl)
        obtain ⟨u, hu, hcu⟩ := mem_image.1 (himg ▸ mem_univ (0 : Fin 3))
        obtain ⟨v, hv, hcv⟩ := mem_image.1 (himg ▸ mem_univ (1 : Fin 3))
        have huv : u ≠ v := fun h => by rw [h, hcv] at hcu; exact absurd hcu (by decide)
        refine ⟨s(u, v), mem_sdiff.2 ⟨(hadj u v).1 ((hP.1 s hs.1).2 hu hv huv), fun hB => ?_⟩, fun w hw => by
          rcases Sym2.mem_iff.1 hw with rfl | rfl <;> assumption⟩
        obtain ⟨⟨u', v'⟩, huv', heq⟩ := mem_image.1 hB
        simp only [mem_product, mem_filter, mem_univ, true_and, A, C2] at huv'
        rcases Sym2.eq_iff.1 (show s(u', v') = s(u, v) from heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (dsimp [c] at hcu hcv; split_ifs at hcu hcv <;> first | omega | contradiction)
      · induction e using Sym2.ind with | h u v =>
          obtain ⟨s, _, huniq⟩ := hP.2 u v ((hadj u v).2 (sdiff_subset he))
          rw [huniq s1 ⟨(mem_filter.1 hs1.1).1, hs1.2 u (Sym2.mem_mk_left u v), hs1.2 v (Sym2.mem_mk_right u v)⟩,
            huniq s2 ⟨(mem_filter.1 hs2.1).1, hs2.2 u (Sym2.mem_mk_left u v), hs2.2 v (Sym2.mem_mk_right u v)⟩]
    rw [sum_add_distrib, ← mul_sum, ← card_filter, sum_const, smul_eq_mul, mul_one] at h2
    have := card_sdiff_add_card_eq_card hBE
    omega
  · have hT : ((univ : Finset (Fin n)).offDiag.image Sym2.mk.uncurry).card = n.choose 2 := by
      rw [Sym2.card_image_offDiag, card_univ, Fintype.card_fin]
    obtain ⟨E, hET, hEc⟩ := exists_subset_card_eq (hT ▸ hk)
    have hdiag : ∀ e ∈ E, ¬ e.IsDiag := fun e he => by
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.1 (hET he)
      exact fun h => (mem_offDiag.1 huv).2.2 (Sym2.mk_isDiag_iff.1 h)
    refine le_f E hdiag hEc fun P hP => ?_
    obtain ⟨e, he⟩ := card_pos.1 (show 0 < E.card by omega)
    induction e using Sym2.ind with | h u v =>
      obtain ⟨s, ⟨hs, _, _⟩, _⟩ := hP.2 u v ((fromEdgeSet_adj _).2 ⟨he, fun h => hdiag _ he (Sym2.mk_isDiag_iff.2 h)⟩)
      exact card_pos.2 ⟨s, hs⟩
