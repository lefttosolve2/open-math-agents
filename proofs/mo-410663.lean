import OMAStatements.S_mo_410663
import Mathlib

namespace OMA.P_mo_410663
open Finset SimpleGraph OMA.S_mo_410663

variable {V : Type*} (G : SimpleGraph V)
private abbrev K33 := completeBipartiteGraph (Fin 3) (Fin 3)

private lemma cot (A B : Finset V) (ha : A.card = 3) (hb : B.card = 3)
    (edges : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) : SimpleGraph.IsContained K33 G := by
  classical
  let l := (equivFinOfCardEq ha).symm; let r := (equivFinOfCardEq hb).symm
  let f : Fin 3 ⊕ Fin 3 → V := Sum.elim (fun i => (l i).val) (fun i => (r i).val)
  have cr (i j : Fin 3) : G.Adj (l i).val (r j).val := edges _ (l i).property _ (r j).property
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro x y h; cases x with
    | inl x => cases y with | inl y => simp [completeBipartiteGraph] at h | inr y => exact cr x y
    | inr x => cases y with | inl y => exact (cr y x).symm | inr y => simp [completeBipartiteGraph] at h
  · intro x y h; cases x with
    | inl x => cases y with | inl y => exact congrArg Sum.inl (l.injective (Subtype.ext h)) | inr y => exact False.elim ((cr x y).ne h)
    | inr x => cases y with | inl y => exact False.elim ((cr y x).ne h.symm) | inr y => exact congrArg Sum.inr (r.injective (Subtype.ext h))

private noncomputable def nb (S : Finset V) (v : V) : Finset V := by classical exact S.filter (G.Adj v)

private lemma sd (hG : ¬ SimpleGraph.IsContained K33 G) (S : Finset V) (hS : S.Nonempty) :
    ∃ v ∈ S, (nb G S v).card ^ 3 ≤ 16*S.card^2 := by
  classical
  obtain ⟨v, hv, hmin⟩ := S.exists_min_image (fun x => (nb G S x).card) hS
  refine ⟨v, hv, ?_⟩
  let d := (nb G S v).card; let R := fun (x : V) (T : Finset V) => T ⊆ nb G S x
  have lo x (hx : x ∈ S) : d.choose 3 ≤ ((S.powersetCard 3).bipartiteAbove R x).card := by
    refine (Nat.choose_le_choose 3 (hmin x hx)).trans ?_; rw [← card_powersetCard]
    exact card_le_card fun T hT => by obtain ⟨hs, hc⟩ := mem_powersetCard.mp hT; exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun _ hx => (mem_filter.mp (hs hx)).1, hc⟩, hs⟩
  have hi T (hT : T ∈ S.powersetCard 3) : (S.bipartiteBelow R T).card ≤ 2 := by
    by_contra! h; obtain ⟨B, hB, hcard⟩ := exists_subset_card_eq (show 3 ≤ _ from h)
    exact hG (cot G B T hcard (mem_powersetCard.mp hT).2 fun _ hb _ ha => (mem_filter.mp ((mem_filter.mp (hB hb)).2 ha)).2)
  have cnt := card_nsmul_le_card_nsmul R lo hi; rw [card_powersetCard, nsmul_eq_mul, nsmul_eq_mul] at cnt
  have up : 6 * S.card.choose 3 ≤ S.card^3 := by
    change (Nat.factorial 3) * S.card.choose 3 ≤ _; rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow _ _
  have hc : S.card * (6 * d.choose 3) ≤ S.card * (2*S.card^2) := by nlinarith only [Nat.mul_le_mul_left 6 cnt, Nat.mul_le_mul_left 2 up]
  have hd := Nat.le_of_mul_le_mul_left hc hS.card_pos; change d^3 ≤ _
  by_cases h : d < 3
  · have := Nat.one_le_pow 2 S.card hS.card_pos; have := Nat.pow_le_pow_left (show d ≤ 2 by omega) 3; omega
  · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show 3 ≤ d by omega)
    have he : 6 * d.choose 3 = (a+1)*(a+2)*(a+3) := by
      change (Nat.factorial 3) * d.choose 3 = _; rw [← Nat.descFactorial_eq_factorial_mul_choose, ha, Nat.add_comm 3 a]; simp [Nat.descFactorial]; ring
    rw [he] at hd; rw [ha]; nlinarith [Nat.mul_le_mul_left 8 hd]

private abbrev Pf := {M : G.Subgraph // M.IsPerfectMatching}
private noncomputable def mt (M : Pf G) (v : V) : V := (SimpleGraph.Subgraph.isPerfectMatching_iff.mp M.property v).choose
private lemma ma (M : Pf G) (v : V) : M.val.Adj v (mt G M v) := (SimpleGraph.Subgraph.isPerfectMatching_iff.mp M.property v).choose_spec.1
private lemma mi (M : Pf G) (v w : V) : M.val.Adj v w ↔ mt G M v = w := ⟨M.property.1.eq_of_adj_left (ma G M v), fun h => h ▸ ma G M v⟩
private lemma mn (M : Pf G) (v : V) : mt G M (mt G M v) = v := (mi G M _ _).mp (ma G M v).symm
private lemma me (M N : Pf G) (h : ∀ v, mt G M v = mt G N v) : M = N :=
  Subtype.ext (SimpleGraph.Subgraph.ext (by rw [M.property.2.verts_eq_univ, N.property.2.verts_eq_univ])
    (funext₂ fun v _ => propext (by rw [mi, mi, h v])))

private lemma fb (hG : ¬ SimpleGraph.IsContained K33 G) (n : ℕ) (S : Finset V) (F : Finset (Pf G)) (hs : S.card = 2*n)
    (closed : ∀ M ∈ F, ∀ v ∈ S, mt G M v ∈ S) (agree : ∀ M ∈ F, ∀ N ∈ F, ∀ v ∉ S, mt G M v = mt G N v) : F.card^3 ≤ (64*n^2)^n := by
  classical
  induction n generalizing S F with
  | zero =>
    have he : S = ∅ := card_eq_zero.mp (by simpa using hs)
    exact by simpa using Nat.pow_le_pow_left (card_le_one.mpr fun M hm N hn => me G M N fun x => agree M hm N hn x (by simp [he])) 3
  | succ n ih =>
    by_cases hF : F.Nonempty
    · obtain ⟨v, hv, hd⟩ := sd G hG S (card_pos.mp (by omega))
      let D := nb G S v; let fb' := fun w => F.filter (fun M => mt G M v = w)
      have lds M (hm : M ∈ F) : mt G M v ∈ D := mem_filter.mpr ⟨closed M hm v hv, M.val.adj_sub (ma G M v)⟩
      obtain ⟨M0, h0⟩ := hF; obtain ⟨w, hw, hmax⟩ := D.exists_max_image (fun y => (fb' y).card) ⟨_, lds M0 h0⟩
      have hcard := card_le_mul_card_image_of_maps_to lds _ hmax
      have hwS : w ∈ S := (mem_filter.mp hw).1; have hvw : v ≠ w := (show G.Adj v w from (mem_filter.mp hw).2).ne
      let S' := (S.erase v).erase w
      have hs' : S'.card = 2*n := by dsimp [S']; rw [card_erase_of_mem (mem_erase.mpr ⟨hvw.symm, hwS⟩), card_erase_of_mem hv]; omega
      have aw M (hm : M ∈ fb' w) : mt G M w = v := by rw [← (mem_filter.mp hm).2, mn]
      have cl M (hm : M ∈ fb' w) x (hx : x ∈ S') : mt G M x ∈ S' := by
        obtain ⟨hxw, hxv, hxs⟩ := (show x ≠ w ∧ x ≠ v ∧ x ∈ S by simpa [S'] using hx)
        have bk : mt G M (mt G M x) = x := mn G M x; have atv := (mem_filter.mp hm).2; simp only [S', mem_erase]
        refine ⟨fun h => hxv ?_, fun h => hxw ?_, closed M (mem_filter.mp hm).1 x hxs⟩
        · rw [h, aw M hm] at bk; exact bk.symm
        · rw [h, atv] at bk; exact bk.symm
      have ag M (hm : M ∈ fb' w) N (hn : N ∈ fb' w) x (hx : x ∉ S') : mt G M x = mt G N x := by
        by_cases hxv : x = v; · subst x; exact (mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm
        by_cases hxw : x = w; · subst x; rw [aw M hm, aw N hn]
        · exact agree M (mem_filter.mp hm).1 N (mem_filter.mp hn).1 x fun h => hx (mem_erase.mpr ⟨hxw, mem_erase.mpr ⟨hxv, h⟩⟩)
      have tl := ih S' (fb' w) hs' cl ag
      have dg : D.card^3 ≤ 64*(n+1)^2 := by rw [hs] at hd; nlinarith only [hd]
      have gr : (64*n^2)^n ≤ (64*(n+1)^2)^n := Nat.pow_le_pow_left (by nlinarith) n
      calc F.card^3 ≤ ((fb' w).card * D.card)^3 := Nat.pow_le_pow_left hcard 3
        _ = (fb' w).card^3 * D.card^3 := mul_pow _ _ _
        _ ≤ (64*(n+1)^2)^n * (64*(n+1)^2) := Nat.mul_le_mul (tl.trans gr) dg
        _ = _ := (pow_succ _ _).symm
    · simp [not_nonempty_iff_eq_empty.mp hF]

private lemma sol : type_of% @main := by
  classical refine ⟨64, by decide, fun n G hG => ?_⟩
  let : Fintype (Pf G) := Fintype.ofFinite _
  have h := fb G hG n univ univ (by simp) (by simp) (by simp)
  change (Nat.card (Pf G))^3 ≤ _; simpa only [card_univ, Nat.card_eq_fintype_card] using h

end OMA.P_mo_410663

theorem OMA.solution : type_of% @OMA.S_mo_410663.main := OMA.P_mo_410663.sol
