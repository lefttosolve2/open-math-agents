import FormalConjectures.ErdosProblems.«1017»
import Mathlib

def OMA.answer : ℕ → ℕ → ℕ := fun n k =>
  if k ≤ (n - n / 2) * (n / 2) + ((n - n / 2) / 2) * ((n - n / 2) - (n - n / 2) / 2)
  then 2 * ((n - n / 2) * (n / 2)) - k else 1

section
open Finset SimpleGraph

private lemma lf {n k t : ℕ} (E : Finset (Sym2 (Fin n))) (hE : ∀ e ∈ E, ¬ e.IsDiag) (hEc : #E = k)
    (h : ∀ P : Finset (Finset (Fin n)), (fromEdgeSet (E : Set (Sym2 (Fin n)))).IsCliqueEdgePartition P → t ≤ #P) :
    t ≤ Erdos1017.f n k := by
  have hG : (fromEdgeSet (E : Set (Sym2 (Fin n)))).edgeSet.ncard = k := by
    rw [edgeSet_fromEdgeSet, show (E : Set (Sym2 (Fin n))) \ Sym2.diagSet = E by
      ext e; simp only [Set.mem_sdiff, mem_coe, Sym2.mem_diagSet]; exact ⟨And.left, fun he => ⟨he, hE e he⟩⟩,
      Set.ncard_coe_finset, hEc]
  obtain ⟨P, hP, hle⟩ := Erdos1017.partition_card_le_f n k _ hG
  exact (h P hP).trans hle

private lemma cc {V : Type*} [DecidableEq V] (S T : Finset V) (h : Disjoint S T) :
    #((S ×ˢ T).image fun p : V × V => s(p.1, p.2)) = #S * #T := by
  rw [card_image_of_injOn, card_product]
  rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' heq
  simp only [coe_product, Set.mem_prod, mem_coe] at hab hab'
  rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd hab.1 (disjoint_right.1 h hab'.2)

private lemma ky {V : Type*} [Fintype V] [DecidableEq V] (c : V → Fin 3) (E : Finset (Sym2 V))
    (hcol : ∀ u v, s(u, v) ∈ E → c u ≠ c v) (P : Finset (Finset V))
    (hP : (fromEdgeSet (E : Set (Sym2 V))).IsCliqueEdgePartition P)
    (X : Finset (Sym2 V)) (hXE : X ⊆ E) (hX : ∀ u v, s(u, v) ∈ E → c u ≠ 2 → c v ≠ 2 → s(u, v) ∈ X) :
    #E ≤ #P + 2 * #X := by
  classical
  let G := fromEdgeSet (E : Set (Sym2 V))
  have hadj u v : G.Adj u v ↔ s(u, v) ∈ E := by
    rw [fromEdgeSet_adj]; exact ⟨And.left, fun he => ⟨he, fun h => hcol u v he (congrArg c h)⟩⟩
  have hinj s (hs : s ∈ P) : Set.InjOn c (s : Set V) := fun u hu v hv huv =>
    by_contra fun hne => hcol u v ((hadj u v).1 ((hP.1 s hs).2 hu hv hne)) huv
  have h1 : E ⊆ P.biUnion fun s => s.offDiag.image Sym2.mk.uncurry := fun e he => by
    induction e using Sym2.ind with | h u v =>
      obtain ⟨s, ⟨hs, hu, hv⟩, _⟩ := hP.2 u v ((hadj u v).2 he)
      exact mem_biUnion.2 ⟨s, hs, mem_image.2 ⟨(u, v), mem_offDiag.2 ⟨hu, hv, ((hadj u v).2 he).ne⟩, rfl⟩⟩
  have h2 : #E ≤ ∑ s ∈ P, (1 + 2 * if #s = 3 then 1 else 0) :=
    (card_le_card h1).trans <| card_biUnion_le.trans <| sum_le_sum fun s hs => by
      have hle : #s ≤ 3 := by simpa using card_le_card_of_injOn c (fun _ _ => mem_univ _) (hinj s hs)
      have hge := (hP.1 s hs).1
      rw [Sym2.card_image_offDiag]; interval_cases #s <;> simp
  have h3 : #(P.filter fun s => #s = 3) ≤ #X :=
    card_le_card_of_forall_subsingleton (fun s e => ∀ v ∈ e, v ∈ s) (fun s hs => by
      rw [mem_filter] at hs
      have himg : s.image c = univ := eq_univ_of_card _ (by rw [card_image_of_injOn (hinj s hs.1), hs.2]; rfl)
      obtain ⟨u, hu, hcu⟩ := mem_image.1 (himg ▸ mem_univ (0 : Fin 3))
      obtain ⟨v, hv, hcv⟩ := mem_image.1 (himg ▸ mem_univ (1 : Fin 3))
      have huv : u ≠ v := fun h => by rw [h, hcv] at hcu; exact absurd hcu (by decide)
      refine ⟨s(u, v), hX u v ((hadj u v).1 ((hP.1 s hs.1).2 hu hv huv)) (by rw [hcu]; decide) (by rw [hcv]; decide), fun w hw => ?_⟩
      rcases Sym2.mem_iff.1 hw with rfl | rfl <;> assumption) fun e he s1 hs1 s2 hs2 => by
      induction e using Sym2.ind with | h u v =>
        obtain ⟨s, _, huniq⟩ := hP.2 u v ((hadj u v).2 (hXE he))
        rw [huniq s1 ⟨(mem_filter.1 hs1.1).1, hs1.2 u (Sym2.mem_mk_left u v), hs1.2 v (Sym2.mem_mk_right u v)⟩,
          huniq s2 ⟨(mem_filter.1 hs2.1).1, hs2.2 u (Sym2.mem_mk_left u v), hs2.2 v (Sym2.mem_mk_right u v)⟩]
  rw [sum_add_distrib, ← mul_sum, ← card_filter] at h2
  simp only [sum_const, smul_eq_mul, mul_one] at h2; omega

private lemma bm {n k a q p : ℕ} (hq : q + a = n) (hp : p ≤ q)
    (hk1 : q * a ≤ k) (hk2 : k ≤ q * a + p * (q - p)) : 2 * (q * a) - k ≤ Erdos1017.f n k := by
  classical
  obtain ⟨C2, -, hC2⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := a) (by simp; omega)
  have hA : #C2ᶜ = q := by rw [card_compl, hC2, Fintype.card_fin]; omega
  obtain ⟨C0, hC0A, hC0⟩ := exists_subset_card_eq (s := C2ᶜ) (n := p) (by omega)
  have hC1 : #(C2ᶜ \ C0) = q - p := by have := card_sdiff_add_card_eq_card hC0A; omega
  let c (v : Fin n) : Fin 3 := if v ∈ C2 then 2 else if v ∈ C0 then 0 else 1
  let B := (C2ᶜ ×ˢ C2).image fun p : Fin n × Fin n => s(p.1, p.2)
  let X0 := (C0 ×ˢ (C2ᶜ \ C0)).image fun p : Fin n × Fin n => s(p.1, p.2)
  have hBc : #B = q * a := by rw [cc _ _ disjoint_compl_left, hA, hC2]
  have hX0c : #X0 = p * (q - p) := by rw [cc _ _ disjoint_sdiff, hC0, hC1]
  have hBm : ∀ e ∈ B, ∃ u v, e = s(u, v) ∧ c u ≠ 2 ∧ c v = 2 := fun e he => by
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.1 he; rw [mem_product, mem_compl] at huv
    exact ⟨u, v, rfl, by simp only [c, if_neg huv.1]; split_ifs <;> decide, by simp [c, huv.2]⟩
  have hXm : ∀ e ∈ X0, ∃ u v, e = s(u, v) ∧ c u = 0 ∧ c v = 1 := fun e he => by
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.1 he; rw [mem_product, mem_sdiff, mem_compl] at huv
    exact ⟨u, v, rfl, by simp [c, mem_compl.1 (hC0A huv.1), huv.1], by simp [c, huv.2.1, huv.2.2]⟩
  have hdisj : Disjoint B X0 := disjoint_left.2 fun e heB heX => by
    obtain ⟨u, v, rfl, _, hv⟩ := hBm e heB; obtain ⟨u', v', heq, hu', hv'⟩ := hXm _ heX
    rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (hv.symm.trans hv') (by decide)
    · exact absurd (hv.symm.trans hu') (by decide)
  obtain ⟨E, hBE, hET, hEc⟩ := exists_subsuperset_card_eq (subset_union_left (s₁ := B) (s₂ := X0))
    (hBc ▸ hk1) (by rw [card_union_of_disjoint hdisj, hBc, hX0c]; exact hk2)
  have hcol : ∀ u v, s(u, v) ∈ E → c u ≠ c v := fun u v he => by
    rcases mem_union.1 (hET he) with h | h
    · obtain ⟨u', v', heq, hu', hv'⟩ := hBm _ h
      rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact fun h => hu' (h.trans hv')
      · exact fun h => hu' (h.symm.trans hv')
    · obtain ⟨u', v', heq, hu', hv'⟩ := hXm _ h
      rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hu', hv'] <;> decide
  refine lf E (fun e he => by induction e using Sym2.ind with | h u v => exact fun h => hcol u v he (congrArg c (Sym2.mk_isDiag_iff.1 h))) hEc fun P hP => ?_
  have hkey := ky c E hcol P hP (E \ B) sdiff_subset fun u v he hu hv => mem_sdiff.2 ⟨he, fun hB => by
    obtain ⟨u', v', heq, _, hv'⟩ := hBm _ hB
    rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hv hv'
    · exact hu hv'⟩
  have := card_sdiff_add_card_eq_card hBE; omega

theorem OMA.solution : Erdos1017.erdos_1017.lower_bound.answer = OMA.answer →
    type_of% @Erdos1017.erdos_1017.lower_bound := by
  intro h; rw [h]; intro n k hk hnk; unfold OMA.answer; split_ifs with hif
  · refine bm (a := n / 2) (q := n - n / 2) (p := (n - n / 2) / 2) (by omega) (by omega) ?_ hif
    rcases Nat.even_or_odd n with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [show (a + a) / 2 = a by omega, show a + a - a = a by omega]; nlinarith
    · rw [show (2 * a + 1) / 2 = a by omega, show 2 * a + 1 - a = a + 1 by omega]; nlinarith
  · classical
    have hT : #((univ : Finset (Fin n)).offDiag.image Sym2.mk.uncurry) = n.choose 2 := by rw [Sym2.card_image_offDiag, card_univ, Fintype.card_fin]
    obtain ⟨E, hET, hEc⟩ := exists_subset_card_eq (hT ▸ hk)
    have hdiag : ∀ e ∈ E, ¬ e.IsDiag := fun e he => by
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.1 (hET he)
      exact fun h => (mem_offDiag.1 huv).2.2 (Sym2.mk_isDiag_iff.1 h)
    refine lf E hdiag hEc fun P hP => ?_
    obtain ⟨e, he⟩ := card_pos.1 (by omega : 0 < #E)
    induction e using Sym2.ind with | h u v =>
      obtain ⟨s, ⟨hs, _, _⟩, _⟩ := hP.2 u v ((fromEdgeSet_adj _).2 ⟨he, fun h => hdiag _ he (Sym2.mk_isDiag_iff.2 h)⟩)
      exact card_pos.2 ⟨s, hs⟩

end
