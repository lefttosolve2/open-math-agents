import OMAStatements.S_oeis_a126237

/-!
# A126237: Huffman codeword lengths for frequencies 1, ..., n have no gaps

For every n ≥ 2 and every run of Huffman's algorithm (any tie-breaking) on the weights
1, ..., n, every integer between the shortest and the longest codeword length is the length of
some codeword (Dean Hickerson's 2006 conjecture), and consequently the number of distinct
codeword lengths, minus 1, is ⌊log₂ n⌋, or ⌊log₂ n⌋ - 1 when n = 3·2^k - 1.

Credits.
* Code trees and Huffman steps: the A126235/A126236 statements by @w601sxs.
* Phase 1, existence of Huffman runs, forced merges and the longest codeword in the near-equal
  phase: adapted from proofs/oeis-a126236.lean (pull request #29604 by @thtsben2), the Lean proof
  of A126236 (settled by Kamila Szewczyk).
* The near-equal phase analysis of the shortest codeword: from the proof of A126235 (pull
  request #68981).
* New here: exact length sets of the phase-1 trees ({1, ..., v₂(j)+1} for the tree of index
  j, tracked here for powers of 2) and the fact that a tree ending at the shallowest level keeps
  all its lengths, shifted (`phase2_sub`). The heaviest phase-1 tree (index 2^k) ends at depth
  P = ⌊log₂ m⌋ and contributes every length from P+1 to P+k+1, which is the longest codeword;
  when the shortest codeword is P, the leaf n supplies it.
-/

namespace OMA

open OMA.S_oeis_a126237
open CodeTree
open Classical

/-! ## Copied Huffman-step helpers (from proofs/oeis-a126236.lean, PR #29604 by @thtsben2) -/

private lemma multiset_exists_min_weight (F : Multiset CodeTree) (hF : F ≠ 0) :
    ∃ a ∈ F, ∀ t ∈ F, a.weight ≤ t.weight := by
  classical
  have hne : F.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    exact hF
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image F.toFinset CodeTree.weight hne
  exact ⟨a, Multiset.mem_toFinset.mp ha, fun t ht => hmin t (Multiset.mem_toFinset.mpr ht)⟩

private lemma huffman_singleton_eq {t T : CodeTree}
    (h : Relation.ReflTransGen HuffmanStep {t} {T}) : t = T := by
  rcases Relation.ReflTransGen.cases_head h with heq | hstep
  · exact Multiset.singleton_inj.mp heq
  · rcases hstep with ⟨F', hst, _⟩
    generalize hsrc : ({t} : Multiset CodeTree) = src at hst
    cases hst with
    | merge G a b _ _ =>
      have hc := congrArg Multiset.card hsrc
      simp only [Multiset.card_singleton, Multiset.card_cons] at hc
      omega

/-! ## New: structure of one round of Huffman's algorithm on near-equal weights -/

private def NearEq (F : Multiset CodeTree) : Prop := ∀ s ∈ F, ∀ t ∈ F, s.weight < 2 * t.weight

private def PLe (p q : CodeTree × CodeTree) : Prop :=
  p.1.weight ≤ q.1.weight ∧ p.1.weight ≤ q.2.weight ∧ p.2.weight ≤ q.1.weight ∧
    p.2.weight ≤ q.2.weight

private def pnode (p : CodeTree × CodeTree) : CodeTree := node p.1 p.2

private def pel (p : CodeTree × CodeTree) : Multiset CodeTree := p.1 ::ₘ {p.2}

private def SymOrd (ps : Multiset (CodeTree × CodeTree)) : Prop :=
  ∀ p ∈ ps, ∀ q ∈ ps.erase p, PLe p q ∨ PLe q p

private def RoundOut (F F' : Multiset CodeTree) : Prop :=
  ∃ ps : Multiset (CodeTree × CodeTree), SymOrd ps ∧
    ((F = (ps.map pel).sum ∧ F' = ps.map pnode) ∨
     ∃ t x y o, (x, y) ∈ ps ∧
       (∀ q ∈ ps, x.weight + y.weight ≤ q.1.weight + q.2.weight) ∧
       (∀ q ∈ ps, q.1.weight ≤ t.weight ∧ q.2.weight ≤ t.weight) ∧
       o.weight = t.weight + (x.weight + y.weight) ∧
       o.minCodewordLength =
         min t.minCodewordLength (min x.minCodewordLength y.minCodewordLength + 1) + 1 ∧
       F = t ::ₘ (ps.map pel).sum ∧ F' = o ::ₘ (ps.erase (x, y)).map pnode ∧
       t.codewordLengths.image (· + 1) ⊆ o.codewordLengths)

private lemma pnode_injective : Function.Injective pnode := by
  intro p q h
  simp only [pnode, node.injEq] at h
  exact Prod.ext h.1 h.2

private lemma pnode_weight (p : CodeTree × CodeTree) :
    (pnode p).weight = p.1.weight + p.2.weight := rfl

private lemma pnode_min (p : CodeTree × CodeTree) :
    (pnode p).minCodewordLength = min p.1.minCodewordLength p.2.minCodewordLength + 1 := rfl

private lemma mem_pel_sum_iff {ps : Multiset (CodeTree × CodeTree)} {c : CodeTree} :
    c ∈ (ps.map pel).sum ↔ ∃ q ∈ ps, c ∈ pel q := by
  change c ∈ Multiset.join (ps.map pel) ↔ _
  rw [Multiset.mem_join]
  constructor
  · rintro ⟨s, hs, hcs⟩
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hs
    exact ⟨q, hq, hcs⟩
  · rintro ⟨q, hq, hcq⟩
    exact ⟨pel q, Multiset.mem_map_of_mem pel hq, hcq⟩

private lemma mem_pel_sum {ps : Multiset (CodeTree × CodeTree)} {q : CodeTree × CodeTree}
    (hq : q ∈ ps) : q.1 ∈ (ps.map pel).sum ∧ q.2 ∈ (ps.map pel).sum :=
  ⟨mem_pel_sum_iff.mpr ⟨q, hq, by simp [pel]⟩, mem_pel_sum_iff.mpr ⟨q, hq, by simp [pel]⟩⟩

private lemma mem_pel_sum_inv {ps : Multiset (CodeTree × CodeTree)} {c : CodeTree}
    (hc : c ∈ (ps.map pel).sum) :
    ∃ q ∈ ps, ∃ d, pel q = c ::ₘ {d} ∧ ((c = q.1 ∧ d = q.2) ∨ (c = q.2 ∧ d = q.1)) := by
  obtain ⟨q, hq, hcs⟩ := mem_pel_sum_iff.mp hc
  refine ⟨q, hq, ?_⟩
  simp only [pel, Multiset.mem_cons, Multiset.mem_singleton] at hcs
  rcases hcs with rfl | rfl
  · exact ⟨q.2, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨q.1, by show q.1 ::ₘ q.2 ::ₘ 0 = q.2 ::ₘ q.1 ::ₘ 0; exact Multiset.cons_swap _ _ _,
      Or.inr ⟨rfl, rfl⟩⟩

private lemma card_pel_sum (ps : Multiset (CodeTree × CodeTree)) :
    ((ps.map pel).sum).card = 2 * Multiset.card ps := by
  induction ps using Multiset.induction_on with
  | empty => simp
  | cons q ps ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_add, ih, Multiset.card_cons]
    simp [pel]
    ring

private lemma symOrd_cons {r : CodeTree × CodeTree} {acc : Multiset (CodeTree × CodeTree)}
    (h : SymOrd acc) (hr : ∀ q ∈ acc, PLe q r) : SymOrd (r ::ₘ acc) := by
  intro p hp q hq
  by_cases hpr : p = r
  · subst hpr
    rw [Multiset.erase_cons_head] at hq
    exact Or.inr (hr q hq)
  · have hpacc : p ∈ acc := by
      rcases Multiset.mem_cons.mp hp with h1 | h1
      · exact absurd h1 hpr
      · exact h1
    rw [Multiset.erase_cons_tail _ (Ne.symm hpr)] at hq
    rcases Multiset.mem_cons.mp hq with rfl | hq'
    · exact Or.inl (hr p hpacc)
    · exact h p hpacc q hq'

private lemma huffman_pick_from_O {O N F' : Multiset CodeTree} {M : ℕ}
    (hO_w : ∀ s ∈ O, s.weight < 2 * M)
    (hN_w : ∀ s ∈ N, 2 * M ≤ s.weight)
    (hO_card : 2 ≤ O.card)
    (hstep : HuffmanStep (O + N) F') :
    ∃ a b R, O = a ::ₘ b ::ₘ R ∧ F' = {node a b} + (R + N) ∧
      (∀ t ∈ R, a.weight ≤ t.weight ∧ b.weight ≤ t.weight) ∧
      (∀ t ∈ N, a.weight ≤ t.weight ∧ b.weight ≤ t.weight) := by
  generalize heq : O + N = src at hstep
  cases hstep with
  | merge G a b ha hb =>
    have hdisj : ∀ x ∈ O, x ∉ N := fun x hxO hxN =>
      absurd (hO_w x hxO) (not_lt_of_ge (hN_w x hxN))
    have ha_O : a ∈ O := by
      by_contra haO
      have haN : a ∈ N := by
        have ha_mem : a ∈ O + N := by rw [heq]; exact Multiset.mem_cons_self a (b ::ₘ G)
        exact (Multiset.mem_add.mp ha_mem).resolve_left haO
      have hO_le : O ≤ b ::ₘ G := by
        rw [Multiset.le_iff_count]
        intro x
        have hc := congrArg (Multiset.count x) heq
        rw [Multiset.count_add, Multiset.count_cons, Multiset.count_cons] at hc
        by_cases hxa : x = a
        · subst hxa
          simp [Multiset.count_eq_zero.mpr haO]
        · simp only [if_neg hxa, add_zero] at hc
          rw [Multiset.count_cons]
          omega
      have hex : ∃ x ∈ O.erase b, True := by
        have hpos : 0 < (O.erase b).card := by
          by_cases hbO : b ∈ O
          · rw [Multiset.card_erase_of_mem hbO, Nat.pred_eq_sub_one]; omega
          · rw [Multiset.erase_of_notMem hbO]; omega
        obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
        exact ⟨x, hx, trivial⟩
      obtain ⟨x, hx, _⟩ := hex
      have hxG : x ∈ G := by
        have hle : O.erase b ≤ G := by
          rw [Multiset.le_iff_count]
          intro y
          have h1 := (Multiset.le_iff_count.mp hO_le) y
          by_cases hyb : y = b
          · subst hyb; simp [Multiset.count_erase_self, Multiset.count_cons] at h1 ⊢; omega
          · simp [Multiset.count_erase_of_ne hyb, Multiset.count_cons, hyb] at h1 ⊢; omega
        exact Multiset.mem_of_le hle hx
      have hxO : x ∈ O := Multiset.mem_of_mem_erase hx
      exact absurd (ha x hxG) (not_le_of_gt (lt_of_lt_of_le (hO_w x hxO) (hN_w a haN)))
    have hO1 : O = a ::ₘ O.erase a := (Multiset.cons_erase ha_O).symm
    have heq1 : b ::ₘ G = O.erase a + N := by
      have h1 : (a ::ₘ b ::ₘ G).erase a = (a ::ₘ (O.erase a + N)).erase a := by
        rw [← heq, ← Multiset.cons_add, ← hO1]
      simpa [Multiset.erase_cons_head] using h1
    have hb_O1 : b ∈ O.erase a := by
      by_contra hbO1
      have hbN : b ∈ N := by
        have hb_mem : b ∈ O.erase a + N := by rw [← heq1]; exact Multiset.mem_cons_self b G
        exact (Multiset.mem_add.mp hb_mem).resolve_left hbO1
      have hpos : 0 < (O.erase a).card := by
        rw [Multiset.card_erase_of_mem ha_O, Nat.pred_eq_sub_one]; omega
      obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
      have hxO : x ∈ O := Multiset.mem_of_mem_erase hx
      have hxG : x ∈ G := by
        have hle : O.erase a ≤ G := by
          rw [Multiset.le_iff_count]
          intro y
          have hc := congrArg (Multiset.count y) heq1
          simp only [Multiset.count_add, Multiset.count_cons] at hc
          by_cases hyb : y = b
          · subst hyb; simp [Multiset.count_eq_zero.mpr hbO1]
          · simp only [if_neg hyb, add_zero] at hc; omega
        exact Multiset.mem_of_le hle hx
      exact absurd (hb x hxG) (not_le_of_gt (lt_of_lt_of_le (hO_w x hxO) (hN_w b hbN)))
    set R := (O.erase a).erase b
    have hO2 : O = a ::ₘ b ::ₘ R := by rw [hO1, Multiset.cons_erase hb_O1]
    have hG : G = R + N := by
      have h1 : (b ::ₘ G).erase b = (b ::ₘ (R + N)).erase b := by
        rw [heq1, ← Multiset.cons_erase hb_O1, Multiset.cons_add]
      simpa [Multiset.erase_cons_head] using h1
    refine ⟨a, b, R, hO2, by rw [hG], ?_, ?_⟩
    · intro t ht
      rw [hG] at ha hb
      exact ⟨ha t (Multiset.mem_add.mpr (Or.inl ht)), hb t (Multiset.mem_add.mpr (Or.inl ht))⟩
    · intro t ht
      rw [hG] at ha hb
      exact ⟨ha t (Multiset.mem_add.mpr (Or.inr ht)), hb t (Multiset.mem_add.mpr (Or.inr ht))⟩

private lemma huffman_pick_one_O {t_max : CodeTree} {N F' : Multiset CodeTree} {M : ℕ}
    (ht_w : t_max.weight < 2 * M)
    (hN_w : ∀ s ∈ N, 2 * M ≤ s.weight)
    (hN_pos : 1 ≤ N.card)
    (hstep : HuffmanStep ({t_max} + N) F') :
    ∃ b ∈ N, (F' = {node t_max b} + N.erase b ∨ F' = {node b t_max} + N.erase b) ∧
      (∀ s ∈ N.erase b, b.weight ≤ s.weight) := by
  generalize heq : ({t_max} + N : Multiset CodeTree) = src at hstep
  cases hstep with
  | merge G a b ha hb =>
    have hdisj : t_max ∉ N := fun htN => absurd ht_w (not_lt_of_ge (hN_w t_max htN))
    have ha_or_b : a = t_max ∨ b = t_max := by
      by_contra hno
      push_neg at hno
      have ht_mem : t_max ∈ a ::ₘ b ::ₘ G := by
        rw [← heq]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self t_max))
      have htG : t_max ∈ G := by
        rcases Multiset.mem_cons.mp ht_mem with h1 | ht'
        · exact absurd h1.symm hno.1
        · rcases Multiset.mem_cons.mp ht' with h2 | htG
          · exact absurd h2.symm hno.2
          · exact htG
      have ha_mem : a ∈ {t_max} + N := by rw [heq]; exact Multiset.mem_cons_self a (b ::ₘ G)
      have haN : a ∈ N := by
        rcases Multiset.mem_add.mp ha_mem with h1 | h2
        · exact absurd (Multiset.mem_singleton.mp h1) hno.1
        · exact h2
      exact absurd (ha t_max htG) (not_le_of_gt (lt_of_lt_of_le ht_w (hN_w a haN)))
    rcases ha_or_b with rfl | rfl
    · have hG_eq : b ::ₘ G = N := by
        have h1 : (a ::ₘ b ::ₘ G).erase a = ({a} + N).erase a := by rw [heq]
        simpa [Multiset.singleton_add, Multiset.erase_cons_head] using h1
      have hbN : b ∈ N := by rw [← hG_eq]; exact Multiset.mem_cons_self b G
      have hG : G = N.erase b := by rw [← hG_eq, Multiset.erase_cons_head]
      refine ⟨b, hbN, Or.inl (by rw [hG]), fun s hs => hb s (by rw [hG]; exact hs)⟩
    · have hG_eq : a ::ₘ G = N := by
        have h1 : (b ::ₘ a ::ₘ G).erase b = ({b} + N).erase b := by
          rw [Multiset.cons_swap, heq]
        simpa [Multiset.singleton_add, Multiset.erase_cons_head] using h1
      have haN : a ∈ N := by rw [← hG_eq]; exact Multiset.mem_cons_self a G
      have hG : G = N.erase a := by rw [← hG_eq, Multiset.erase_cons_head]
      refine ⟨a, haN, Or.inr (by rw [hG]), fun s hs => ha s (by rw [hG]; exact hs)⟩

private lemma round_struct (T : CodeTree) (M : ℕ) (F : Multiset CodeTree)
    (hFw : ∀ s ∈ F, M ≤ s.weight ∧ s.weight < 2 * M) :
    ∀ (k : ℕ) (O : Multiset CodeTree) (acc : Multiset (CodeTree × CodeTree)),
      O.card = k →
      F = O + (acc.map pel).sum →
      SymOrd acc →
      (∀ q ∈ acc, ∀ s ∈ O, q.1.weight ≤ s.weight ∧ q.2.weight ≤ s.weight) →
      2 ≤ k + 2 * Multiset.card acc →
      Relation.ReflTransGen HuffmanStep (O + acc.map pnode) {T} →
      ∃ F', RoundOut F F' ∧ F'.card = (k + 2 * Multiset.card acc) / 2 ∧ NearEq F' ∧
        Relation.ReflTransGen HuffmanStep F' {T} := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro O acc hk hF hsym hord hcard hreach
    -- weights of the elements of the pairs formed so far
    have hacc_w : ∀ q ∈ acc, (M ≤ q.1.weight ∧ q.1.weight < 2 * M) ∧
        (M ≤ q.2.weight ∧ q.2.weight < 2 * M) := by
      intro q hq
      have h := mem_pel_sum hq
      exact ⟨hFw _ (by rw [hF]; exact Multiset.mem_add.mpr (Or.inr h.1)),
        hFw _ (by rw [hF]; exact Multiset.mem_add.mpr (Or.inr h.2))⟩
    have hO_w : ∀ s ∈ O, M ≤ s.weight ∧ s.weight < 2 * M := fun s hs =>
      hFw s (by rw [hF]; exact Multiset.mem_add.mpr (Or.inl hs))
    have hN_w : ∀ s ∈ acc.map pnode, 2 * M ≤ s.weight ∧ s.weight < 4 * M := by
      intro s hs
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hs
      have := hacc_w q hq
      rw [pnode_weight]
      omega
    by_cases hk0 : k = 0
    · -- every tree of the round is paired
      subst hk0
      have hO0 : O = 0 := Multiset.card_eq_zero.mp hk
      subst hO0
      refine ⟨acc.map pnode, ⟨acc, hsym, Or.inl ⟨by simpa using hF, rfl⟩⟩, ?_, ?_, ?_⟩
      · simp
      · intro s hs t ht
        have h1 := hN_w s hs
        have h2 := hN_w t ht
        omega
      · simpa using hreach
    by_cases hk1 : k = 1
    · -- one tree is left over: it is merged with a lightest new tree
      subst hk1
      obtain ⟨t, rfl⟩ := Multiset.card_eq_one.mp hk
      have hacc_pos : 1 ≤ Multiset.card acc := by omega
      have hN_pos : 1 ≤ (acc.map pnode).card := by rw [Multiset.card_map]; exact hacc_pos
      have hstep_cases : ∃ F₁, HuffmanStep ({t} + acc.map pnode) F₁ ∧
          Relation.ReflTransGen HuffmanStep F₁ {T} := by
        rcases Relation.ReflTransGen.cases_head hreach with heq | h
        · exfalso
          have hc := congrArg Multiset.card heq
          rw [Multiset.card_add, Multiset.card_singleton, Multiset.card_singleton] at hc
          omega
        · exact h
      obtain ⟨F₁, hstep, hreach1⟩ := hstep_cases
      have ht_w := hO_w t (Multiset.mem_singleton_self t)
      obtain ⟨b, hbN, hF₁_or, hb_min⟩ :=
        huffman_pick_one_O ht_w.2 (fun s hs => (hN_w s hs).1) hN_pos hstep
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Multiset.mem_map.mp hbN
      have hNerase : (acc.map pnode).erase (pnode (x, y)) = (acc.erase (x, y)).map pnode :=
        (Multiset.map_erase pnode pnode_injective (x, y) acc).symm
      have hmin_sum : ∀ q ∈ acc, x.weight + y.weight ≤ q.1.weight + q.2.weight := by
        intro q hq
        by_cases hqe : pnode q = pnode (x, y)
        · have := congrArg weight hqe
          simp only [pnode_weight] at this
          omega
        · have hmem : pnode q ∈ (acc.map pnode).erase (pnode (x, y)) :=
            (Multiset.mem_erase_of_ne hqe).mpr (Multiset.mem_map_of_mem pnode hq)
          have := hb_min _ hmem
          rw [pnode_weight, pnode_weight] at this
          exact this
      have ht_ge : ∀ q ∈ acc, q.1.weight ≤ t.weight ∧ q.2.weight ≤ t.weight := fun q hq =>
        hord q hq t (Multiset.mem_singleton_self t)
      have hbw := hN_w _ hbN
      -- the new forest, in both orientations of the last merge
      have key : ∀ o, o.weight = t.weight + (x.weight + y.weight) →
          o.minCodewordLength =
            min t.minCodewordLength (min x.minCodewordLength y.minCodewordLength + 1) + 1 →
          t.codewordLengths.image (· + 1) ⊆ o.codewordLengths →
          F₁ = {o} + (acc.map pnode).erase (pnode (x, y)) →
          ∃ F', RoundOut ({t} + (acc.map pel).sum) F' ∧
            F'.card = (1 + 2 * Multiset.card acc) / 2 ∧ NearEq F' ∧
            Relation.ReflTransGen HuffmanStep F' {T} := by
        intro o how hom hol hF₁
        refine ⟨F₁, ⟨acc, hsym, Or.inr ⟨t, x, y, o, hxy, hmin_sum, ht_ge, how, hom, ?_, ?_, hol⟩⟩,
          ?_, ?_, hreach1⟩
        · rw [Multiset.singleton_add]
        · rw [hF₁, hNerase, Multiset.singleton_add]
        · rw [hF₁, Multiset.card_add, Multiset.card_singleton, Multiset.card_erase_of_mem hbN,
            Multiset.card_map, Nat.pred_eq_sub_one]
          omega
        · have hbw' : 2 * M ≤ x.weight + y.weight ∧ x.weight + y.weight < 4 * M := by
            simpa only [pnode_weight] using hbw
          have hbound : ∀ z ∈ F₁, x.weight + y.weight ≤ z.weight ∧
              z.weight < 2 * (x.weight + y.weight) := by
            intro z hz
            rw [hF₁] at hz
            rcases Multiset.mem_add.mp hz with hz1 | hz2
            · rw [Multiset.mem_singleton.mp hz1, how]
              omega
            · have h1 := hb_min z hz2
              have h2 := hN_w z (Multiset.mem_of_mem_erase hz2)
              simp only [pnode_weight] at h1 h2
              omega
          intro s hs u hu
          have h1 := hbound s hs
          have h2 := hbound u hu
          omega
      rw [hF]
      rcases hF₁_or with hF₁ | hF₁
      · exact key _ (by simp [weight, pnode]) (by simp [minCodewordLength, pnode])
          (by simp only [codewordLengths]; exact Finset.image_subset_image Finset.subset_union_left) hF₁
      · exact key _ (by simp [weight, pnode]; omega)
          (by simp [minCodewordLength, pnode, min_comm])
          (by simp only [codewordLengths]; exact Finset.image_subset_image Finset.subset_union_right) hF₁
    · -- at least two trees of the round are left: the two lightest are paired
      have hk2 : 2 ≤ O.card := by omega
      have hstep_cases : ∃ F₁, HuffmanStep (O + acc.map pnode) F₁ ∧
          Relation.ReflTransGen HuffmanStep F₁ {T} := by
        rcases Relation.ReflTransGen.cases_head hreach with heq | h
        · exfalso
          have hc := congrArg Multiset.card heq
          rw [Multiset.card_add, Multiset.card_singleton] at hc
          omega
        · exact h
      obtain ⟨F₁, hstep, hreach1⟩ := hstep_cases
      obtain ⟨a, b, R, hO_eq, hF₁_eq, hR_le, _⟩ :=
        huffman_pick_from_O (fun s hs => (hO_w s hs).2) (fun s hs => (hN_w s hs).1) hk2 hstep
      have haO : a ∈ O := by rw [hO_eq]; exact Multiset.mem_cons_self _ _
      have hbO : b ∈ O := by
        rw [hO_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
      have hR_card : R.card = k - 2 := by
        have hc := congrArg Multiset.card hO_eq
        simp only [Multiset.card_cons] at hc
        omega
      have hsym' : SymOrd ((a, b) ::ₘ acc) := by
        apply symOrd_cons hsym
        intro q hq
        have h1 := hord q hq a haO
        have h2 := hord q hq b hbO
        exact ⟨h1.1, h2.1, h1.2, h2.2⟩
      have hord' : ∀ q ∈ (a, b) ::ₘ acc, ∀ s ∈ R,
          q.1.weight ≤ s.weight ∧ q.2.weight ≤ s.weight := by
        intro q hq s hs
        rcases Multiset.mem_cons.mp hq with rfl | hq'
        · exact hR_le s hs
        · have hsO : s ∈ O := by
            rw [hO_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hs)
          exact hord q hq' s hsO
      have hF' : F = R + (((a, b) ::ₘ acc).map pel).sum := by
        rw [hF, hO_eq, Multiset.map_cons, Multiset.sum_cons]
        simp only [pel, Multiset.cons_add, Multiset.add_cons, Multiset.singleton_add]
      have hreach' : Relation.ReflTransGen HuffmanStep (R + ((a, b) ::ₘ acc).map pnode) {T} := by
        have heq : {node a b} + (R + acc.map pnode) = R + ((a, b) ::ₘ acc).map pnode := by
          rw [Multiset.map_cons, Multiset.singleton_add, Multiset.add_cons]
          rfl
        rw [hF₁_eq, heq] at hreach1
        exact hreach1
      obtain ⟨F', hR', hcard', hne', hreach''⟩ :=
        ih (k - 2) (by omega) R ((a, b) ::ₘ acc) hR_card hF' hsym' hord'
          (by rw [Multiset.card_cons]; omega) hreach'
      refine ⟨F', hR', ?_, hne', hreach''⟩
      rw [hcard', Multiset.card_cons]
      omega

private lemma round_of_nearEq (T : CodeTree) (F : Multiset CodeTree) (hF : NearEq F)
    (h2 : 2 ≤ F.card) (hreach : Relation.ReflTransGen HuffmanStep F {T}) :
    ∃ F', RoundOut F F' ∧ F'.card = F.card / 2 ∧ NearEq F' ∧
      Relation.ReflTransGen HuffmanStep F' {T} := by
  have hF0 : F ≠ 0 := by
    intro h; rw [h, Multiset.card_zero] at h2; omega
  obtain ⟨w, hw, hwmin⟩ := multiset_exists_min_weight F hF0
  have hFw : ∀ s ∈ F, w.weight ≤ s.weight ∧ s.weight < 2 * w.weight := fun s hs =>
    ⟨hwmin s hs, hF s hs w hw⟩
  obtain ⟨F', h1, h2', h3, h4⟩ :=
    round_struct T w.weight F hFw F.card F 0 rfl (by simp) (by intro p hp; simp at hp)
      (by intro q hq; simp at hq) (by simpa using h2) (by simpa using hreach)
  exact ⟨F', h1, by simpa using h2', h3, h4⟩

end OMA
namespace OMA

open OMA.S_oeis_a126237
open CodeTree
open Classical

/-! ## New: counting along one round -/

private lemma countP_pel (P : CodeTree → Prop) [DecidablePred P] (p : CodeTree × CodeTree) :
    (pel p).countP P = (if P p.1 then 1 else 0) + (if P p.2 then 1 else 0) := by
  show (p.1 ::ₘ p.2 ::ₘ 0).countP P = _
  rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_zero]
  omega

private lemma two_mul_countP_le (P : CodeTree → Prop) [DecidablePred P]
    (Q : CodeTree × CodeTree → Prop) [DecidablePred Q] (ps : Multiset (CodeTree × CodeTree))
    (h : ∀ q ∈ ps, Q q → P q.1 ∧ P q.2) :
    2 * ps.countP Q ≤ ((ps.map pel).sum).countP P := by
  induction ps using Multiset.induction_on with
  | empty => simp
  | cons q ps ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.countP_add, Multiset.countP_cons,
      countP_pel]
    have ih' := ih (fun q' hq' => h q' (Multiset.mem_cons_of_mem hq'))
    have hq := h q (Multiset.mem_cons_self q ps)
    by_cases hQ : Q q
    · obtain ⟨h1, h2⟩ := hq hQ
      simp only [hQ, h1, h2, if_true]
      omega
    · simp only [hQ, if_false]
      split_ifs <;> omega

private lemma countP_le_two_mul (P : CodeTree → Prop) [DecidablePred P]
    (Q : CodeTree × CodeTree → Prop) [DecidablePred Q] (ps : Multiset (CodeTree × CodeTree))
    (h : ∀ q ∈ ps, (P q.1 ∨ P q.2) → Q q) :
    ((ps.map pel).sum).countP P ≤ 2 * ps.countP Q := by
  induction ps using Multiset.induction_on with
  | empty => simp
  | cons q ps ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.countP_add, Multiset.countP_cons,
      countP_pel]
    have ih' := ih (fun q' hq' => h q' (Multiset.mem_cons_of_mem hq'))
    have hq := h q (Multiset.mem_cons_self q ps)
    by_cases hQ : Q q
    · simp only [hQ, if_true]
      split_ifs <;> omega
    · have h1 : ¬ P q.1 := fun hp => hQ (hq (Or.inl hp))
      have h2 : ¬ P q.2 := fun hp => hQ (hq (Or.inr hp))
      simp only [hQ, h1, h2, if_false]
      omega

private lemma countP_map_pnode (R : CodeTree → Prop) [DecidablePred R]
    (ps : Multiset (CodeTree × CodeTree)) :
    (ps.map pnode).countP R = ps.countP (fun q => R (pnode q)) := by
  induction ps using Multiset.induction_on with
  | empty => simp
  | cons q ps ih =>
    rw [Multiset.map_cons, Multiset.countP_cons, Multiset.countP_cons, ih]

/-- `2 ^ (log m + 1) - m`: the number of trees of a near-equal forest of size `m` that end at the
smallest depth `log m` (the others end one level deeper). -/
private def Sl (m : ℕ) : ℕ := 2 ^ (Nat.log 2 m + 1) - m

private lemma Sl_one : Sl 1 = 1 := by simp [Sl]

private lemma Sl_facts (m : ℕ) (hm : 2 ≤ m) :
    Nat.log 2 (m / 2) + 1 = Nat.log 2 m ∧
    (m % 2 = 0 → 2 * Sl (m / 2) = Sl m) ∧
    (m % 2 = 1 → 2 * Sl (m / 2) = Sl m + 1) ∧
    (m % 2 = 1 → Sl m + 2 ≤ m) ∧ 1 ≤ Sl m ∧ 1 ≤ Sl (m / 2) := by
  set p := Nat.log 2 m with hp
  have hp1 : 1 ≤ p := Nat.log_pos (by norm_num) hm
  have hlo : 2 ^ p ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hhi : m < 2 ^ (p + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hdiv : Nat.log 2 (m / 2) = p - 1 := by rw [Nat.log_div_base, hp]
  have hpow : 2 ^ p = 2 * 2 ^ (p - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hpow1 : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [Nat.pow_succ]; ring
  have hS : Sl m = 2 ^ (p + 1) - m := rfl
  have hS2 : Sl (m / 2) = 2 ^ p - m / 2 := by
    simp only [Sl, hdiv]
    rw [Nat.sub_add_cancel hp1]
  refine ⟨by rw [hdiv]; omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; rw [hS, hS2]; omega
  · intro _; rw [hS, hS2]; omega
  · intro _; rw [hS]; omega
  · rw [hS]; omega
  · rw [hS2]; omega

/-- Every tree of the next round is at least one level deeper. -/
private lemma round_min_ge {F F' : Multiset CodeTree} (hR : RoundOut F F') {μ : ℕ}
    (hμ : ∀ c ∈ F, μ ≤ c.minCodewordLength) :
    ∀ c' ∈ F', μ + 1 ≤ c'.minCodewordLength := by
  obtain ⟨ps, _, hcase⟩ := hR
  rcases hcase with ⟨hF, hF'⟩ | ⟨t, x, y, o, hxy, _, _, _, hom, hF, hF', -⟩
  · intro c' hc'
    rw [hF'] at hc'
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hc'
    have h := mem_pel_sum hq
    have h1 := hμ _ (by rw [hF]; exact h.1)
    have h2 := hμ _ (by rw [hF]; exact h.2)
    rw [pnode_min]
    omega
  · have hsum : ∀ s ∈ (ps.map pel).sum, μ ≤ s.minCodewordLength := fun s hs =>
      hμ s (by rw [hF]; exact Multiset.mem_cons_of_mem hs)
    intro c' hc'
    rw [hF'] at hc'
    rcases Multiset.mem_cons.mp hc' with rfl | hc''
    · have ht := hμ t (by rw [hF]; exact Multiset.mem_cons_self _ _)
      have hx := hsum x (mem_pel_sum hxy).1
      have hy := hsum y (mem_pel_sum hxy).2
      rw [hom]
      omega
    · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hc''
      have h := mem_pel_sum (Multiset.mem_of_mem_erase hq)
      have h1 := hsum _ h.1
      have h2 := hsum _ h.2
      rw [pnode_min]
      omega

/-- Facts about the odd case of a round shared by `round_le` and `round_gt`. -/
private lemma odd_facts {F : Multiset CodeTree} (hF : NearEq F) {ps : Multiset (CodeTree × CodeTree)}
    {t x y o : CodeTree} (hxy : (x, y) ∈ ps)
    (ht_ge : ∀ q ∈ ps, q.1.weight ≤ t.weight ∧ q.2.weight ≤ t.weight)
    (how : o.weight = t.weight + (x.weight + y.weight))
    (hFeq : F = t ::ₘ (ps.map pel).sum) :
    (∀ q ∈ ps, (pnode q).weight < o.weight) ∧ (∀ s ∈ F, s.weight ≤ t.weight) := by
  have hsumF : ∀ s ∈ (ps.map pel).sum, s ∈ F := fun s hs => by
    rw [hFeq]; exact Multiset.mem_cons_of_mem hs
  have hxF := hsumF x (mem_pel_sum hxy).1
  have hyF := hsumF y (mem_pel_sum hxy).2
  constructor
  · intro q hq
    have hq2 := hsumF _ (mem_pel_sum hq).2
    have h1 := hF _ hq2 x hxF
    have h2 := hF _ hq2 y hyF
    have h3 := (ht_ge q hq).1
    rw [pnode_weight, how]
    omega
  · intro s hs
    rw [hFeq] at hs
    rcases Multiset.mem_cons.mp hs with rfl | hs'
    · exact le_rfl
    · obtain ⟨q, hq, d, _, hcd⟩ := mem_pel_sum_inv hs'
      have := ht_ge q hq
      rcases hcd with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega

private lemma F_odd_split {F : Multiset CodeTree} {ps L rest : Multiset (CodeTree × CodeTree)}
    {t x y c d : CodeTree} {p0 : CodeTree × CodeTree}
    (hF : F = t ::ₘ (ps.map pel).sum) (hpsL : ps = (x, y) ::ₘ L) (hLr : L = p0 ::ₘ rest)
    (hpel : pel p0 = c ::ₘ {d}) :
    F = c ::ₘ t ::ₘ x ::ₘ y ::ₘ d ::ₘ (rest.map pel).sum := by
  subst hF hpsL hLr
  rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, hpel]
  simp only [pel, Multiset.cons_add, Multiset.singleton_add]
  rw [Multiset.cons_swap y c, Multiset.cons_swap x c, Multiset.cons_swap t c]

/-- If fewer than `Sl m` other trees are at least as heavy as `c`, then the tree containing `c` in
the next round has the same property, and is at most one level deeper. -/
private lemma round_le {F F' : Multiset CodeTree} (hR : RoundOut F F') (hne : NearEq F)
    (hm : 2 ≤ F.card) {c : CodeTree} (hc : c ∈ F)
    (hh : (F.erase c).countP (fun t => c.weight ≤ t.weight) < Sl F.card) :
    ∃ c' ∈ F', c'.minCodewordLength ≤ c.minCodewordLength + 1 ∧
      c.codewordLengths.image (· + 1) ⊆ c'.codewordLengths ∧
      (F'.erase c').countP (fun t => c'.weight ≤ t.weight) < Sl (F.card / 2) := by
  obtain ⟨_, hev, hod, hodd2, _, hS2⟩ := Sl_facts F.card hm
  obtain ⟨ps, hsym, hcase⟩ := hR
  rcases hcase with ⟨hF, hF'⟩ | ⟨t, x, y, o, hxy, hxymin, ht_ge, how, hom, hF, hF', hol⟩
  · -- every tree is paired
    have hcard : F.card = 2 * Multiset.card ps := by rw [hF, card_pel_sum]
    obtain ⟨p0, hp0, d, hpel, hcd⟩ :=
      mem_pel_sum_inv (show c ∈ (ps.map pel).sum by rw [← hF]; exact hc)
    set rest := ps.erase p0 with hrest
    have hps : ps = p0 ::ₘ rest := (Multiset.cons_erase hp0).symm
    have hFeq : F = c ::ₘ d ::ₘ (rest.map pel).sum := by
      rw [hF, hps, Multiset.map_cons, Multiset.sum_cons, hpel]
      simp
    refine ⟨pnode p0, by rw [hF']; exact Multiset.mem_map_of_mem pnode hp0, ?_, ?_, ?_⟩
    · rw [pnode_min]
      rcases hcd with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    · simp only [pnode, codewordLengths]
      rcases hcd with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Finset.image_subset_image Finset.subset_union_left
      · exact Finset.image_subset_image Finset.subset_union_right
    · have hF'e : F'.erase (pnode p0) = rest.map pnode := by
        rw [hF', hrest, Multiset.map_erase pnode pnode_injective]
      rw [hF'e, countP_map_pnode]
      have hle : 2 * rest.countP (fun q => (pnode p0).weight ≤ (pnode q).weight) ≤
          ((rest.map pel).sum).countP (fun t => c.weight ≤ t.weight) := by
        apply two_mul_countP_le
        intro q hq hw
        rw [pnode_weight, pnode_weight] at hw
        have hord := hsym p0 hp0 q hq
        simp only [PLe] at hord
        rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hge : ((rest.map pel).sum).countP (fun t => c.weight ≤ t.weight) ≤
          (F.erase c).countP (fun t => c.weight ≤ t.weight) := by
        rw [hFeq, Multiset.erase_cons_head, Multiset.countP_cons]
        omega
      have hmod : F.card % 2 = 0 := by omega
      have := hev hmod
      omega
  · -- one tree `t` is left over and merged with a lightest pair `(x, y)`
    have hcard : F.card = 2 * Multiset.card ps + 1 := by
      rw [hF, Multiset.card_cons, card_pel_sum]
    have hmod : F.card % 2 = 1 := by omega
    have hodS := hod hmod
    have hodS2 := hodd2 hmod
    obtain ⟨ho_heavy, ht_max⟩ := odd_facts hne hxy ht_ge how hF
    set L := ps.erase (x, y) with hL
    have hpsL : ps = (x, y) ::ₘ L := (Multiset.cons_erase hxy).symm
    rcases Multiset.mem_cons.mp (show c ∈ t ::ₘ (ps.map pel).sum by rw [← hF]; exact hc)
      with rfl | hcs
    · -- `c` is the left-over tree: it ends in `o`, the strictly heaviest tree of the next round
      refine ⟨o, by rw [hF']; exact Multiset.mem_cons_self _ _, by rw [hom]; omega, hol, ?_⟩
      have hzero : (F'.erase o).countP (fun t => o.weight ≤ t.weight) = 0 := by
        rw [hF', Multiset.erase_cons_head, countP_map_pnode, Multiset.countP_eq_zero]
        intro q hq hle
        have := ho_heavy q (Multiset.mem_of_mem_erase hq)
        omega
      rw [hzero]; exact hS2
    · obtain ⟨p0, hp0, d, hpel, hcd⟩ := mem_pel_sum_inv hcs
      by_cases hp0e : p0 = (x, y)
      · -- `c` is in the lightest pair: then at least `m - 2` other trees are at least as heavy
        exfalso
        subst hp0e
        try dsimp only at hcd
        have hFeq : F = c ::ₘ t ::ₘ d ::ₘ (L.map pel).sum := by
          rw [hF, hpsL, Multiset.map_cons, Multiset.sum_cons, hpel]
          simp [Multiset.cons_swap]
        have hle : 2 * L.countP (fun _ => True) ≤
            ((L.map pel).sum).countP (fun s => c.weight ≤ s.weight) := by
          apply two_mul_countP_le
          intro q hq _
          have hord := hsym (x, y) hxy q hq
          have hmin := hxymin q (Multiset.mem_of_mem_erase hq)
          simp only [PLe] at hord
          try dsimp only at hord hmin
          rcases hcd with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega
        have hct : c.weight ≤ t.weight := ht_max c hc
        have hge : 1 + ((L.map pel).sum).countP (fun s => c.weight ≤ s.weight) ≤
            (F.erase c).countP (fun s => c.weight ≤ s.weight) := by
          rw [hFeq, Multiset.erase_cons_head, Multiset.countP_cons, Multiset.countP_cons]
          simp only [hct, if_true]
          omega
        have hLc : Multiset.card L = Multiset.card ps - 1 := by
          rw [hL, Multiset.card_erase_of_mem hxy]; rfl
        have hps1 : 1 ≤ Multiset.card ps := Multiset.card_pos_iff_exists_mem.mpr ⟨_, hxy⟩
        rw [Multiset.countP_eq_card.mpr (fun _ _ => trivial)] at hle
        omega
      · have hp0L : p0 ∈ L := (Multiset.mem_erase_of_ne hp0e).mpr hp0
        set rest := L.erase p0 with hrest
        have hLr : L = p0 ::ₘ rest := (Multiset.cons_erase hp0L).symm
        have hFeq : F = c ::ₘ t ::ₘ x ::ₘ y ::ₘ d ::ₘ (rest.map pel).sum :=
          F_odd_split hF hpsL hLr hpel
        have hc'F' : pnode p0 ∈ F' := by
          rw [hF']; exact Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem pnode hp0L)
        refine ⟨pnode p0, hc'F', ?_, ?_, ?_⟩
        · rw [pnode_min]
          rcases hcd with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
        · simp only [pnode, codewordLengths]
          rcases hcd with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Finset.image_subset_image Finset.subset_union_left
          · exact Finset.image_subset_image Finset.subset_union_right
        · have hne : o ≠ pnode p0 := by
            intro h; have := ho_heavy p0 hp0; rw [h] at this; omega
          have hF'e : F'.erase (pnode p0) = o ::ₘ rest.map pnode := by
            rw [hF']
            show (o ::ₘ L.map pnode).erase (pnode p0) = o ::ₘ rest.map pnode
            rw [Multiset.erase_cons_tail _ hne, hrest, Multiset.map_erase pnode pnode_injective p0 L]
          rw [hF'e, Multiset.countP_cons, countP_map_pnode]
          have hle : 2 * rest.countP (fun q => (pnode p0).weight ≤ (pnode q).weight) ≤
              ((rest.map pel).sum).countP (fun s => c.weight ≤ s.weight) := by
            apply two_mul_countP_le
            intro q hq hw
            rw [pnode_weight, pnode_weight] at hw
            have hq' : q ∈ ps.erase p0 := by
              rw [hrest, hL, Multiset.erase_comm] at hq
              exact Multiset.mem_of_mem_erase hq
            have hord := hsym p0 hp0 q hq'
            simp only [PLe] at hord
            rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
          have hct : c.weight ≤ t.weight := ht_max c hc
          have hge : 1 + ((rest.map pel).sum).countP (fun s => c.weight ≤ s.weight) ≤
              (F.erase c).countP (fun s => c.weight ≤ s.weight) := by
            rw [hFeq, Multiset.erase_cons_head]
            simp only [Multiset.countP_cons, hct, if_true]
            omega
          split_ifs <;> omega

/-- If every tree of smallest depth `μ` has at least `Sl m` strictly heavier trees, the same holds
one round later with `μ + 1`. -/
private lemma round_gt {F F' : Multiset CodeTree} (hR : RoundOut F F') (hne : NearEq F)
    (hm : 2 ≤ F.card) {μ : ℕ} (hμ : ∀ c ∈ F, μ ≤ c.minCodewordLength)
    (hg : ∀ c ∈ F, c.minCodewordLength = μ →
      Sl F.card ≤ F.countP (fun t => c.weight < t.weight)) :
    ∀ c' ∈ F', c'.minCodewordLength = μ + 1 →
      Sl (F.card / 2) ≤ F'.countP (fun t => c'.weight < t.weight) := by
  obtain ⟨_, hev, hod, _, hS1, _⟩ := Sl_facts F.card hm
  obtain ⟨ps, hsym, hcase⟩ := hR
  -- the tree of depth `μ` inside a pair `p0` whose node has depth `μ + 1`
  have pick : ∀ p0 ∈ ps, (pnode p0).minCodewordLength = μ + 1 →
      (∀ s ∈ pel p0, μ ≤ s.minCodewordLength) →
      ∃ a d, pel p0 = a ::ₘ {d} ∧ a.minCodewordLength = μ ∧
        ((a = p0.1 ∧ d = p0.2) ∨ (a = p0.2 ∧ d = p0.1)) := by
    intro p0 _ hmin hge
    rw [pnode_min] at hmin
    have h1 := hge p0.1 (by simp [pel])
    have h2 := hge p0.2 (by simp [pel])
    by_cases ha : p0.1.minCodewordLength = μ
    · exact ⟨p0.1, p0.2, rfl, ha, Or.inl ⟨rfl, rfl⟩⟩
    · refine ⟨p0.2, p0.1, ?_, by omega, Or.inr ⟨rfl, rfl⟩⟩
      show p0.1 ::ₘ p0.2 ::ₘ 0 = p0.2 ::ₘ p0.1 ::ₘ 0
      exact Multiset.cons_swap _ _ _
  rcases hcase with ⟨hF, hF'⟩ | ⟨t, x, y, o, hxy, hxymin, ht_ge, how, hom, hF, hF', hol⟩
  · have hcard : F.card = 2 * Multiset.card ps := by rw [hF, card_pel_sum]
    intro c' hc' hmin
    rw [hF'] at hc'
    obtain ⟨p0, hp0, rfl⟩ := Multiset.mem_map.mp hc'
    obtain ⟨a, d, hpel, ha, had⟩ := pick p0 hp0 hmin (fun s hs => hμ s (by
      rw [hF]; exact mem_pel_sum_iff.mpr ⟨p0, hp0, hs⟩))
    set rest := ps.erase p0 with hrest
    have hps : ps = p0 ::ₘ rest := (Multiset.cons_erase hp0).symm
    have hFeq : F = a ::ₘ d ::ₘ (rest.map pel).sum := by
      rw [hF, hps, Multiset.map_cons, Multiset.sum_cons, hpel]
      simp
    have haF : a ∈ F := by rw [hFeq]; exact Multiset.mem_cons_self _ _
    have hga := hg a haF ha
    have hle : ((rest.map pel).sum).countP (fun s => a.weight < s.weight) ≤
        2 * rest.countP (fun q => (pnode p0).weight < (pnode q).weight) := by
      apply countP_le_two_mul
      intro q hq hw
      rw [pnode_weight, pnode_weight]
      have hord := hsym p0 hp0 q hq
      simp only [PLe] at hord
      rcases had with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hF'e : F' = pnode p0 ::ₘ rest.map pnode := by
      rw [hF', hps, Multiset.map_cons]
    have hcnt := congrArg (Multiset.countP (fun s => a.weight < s.weight)) hFeq
    rw [Multiset.countP_cons, Multiset.countP_cons] at hcnt
    rw [hF'e, Multiset.countP_cons, countP_map_pnode]
    have hmod : F.card % 2 = 0 := by omega
    have := hev hmod
    simp only [lt_irrefl, if_false] at hcnt ⊢
    split_ifs at hcnt <;> omega
  · have hcard : F.card = 2 * Multiset.card ps + 1 := by
      rw [hF, Multiset.card_cons, card_pel_sum]
    have hmod : F.card % 2 = 1 := by omega
    have hodS := hod hmod
    obtain ⟨ho_heavy, ht_max⟩ := odd_facts hne hxy ht_ge how hF
    have hsumF : ∀ s ∈ (ps.map pel).sum, s ∈ F := fun s hs => by
      rw [hF]; exact Multiset.mem_cons_of_mem hs
    set L := ps.erase (x, y) with hL
    have hpsL : ps = (x, y) ::ₘ L := (Multiset.cons_erase hxy).symm
    intro c' hc' hmin
    rw [hF'] at hc'
    rcases Multiset.mem_cons.mp hc' with rfl | hc''
    · -- the merged tree `o` cannot have depth `μ + 1`: then `t` would have depth `μ`,
      -- but nothing is heavier than `t`
      exfalso
      have htF : t ∈ F := by rw [hF]; exact Multiset.mem_cons_self _ _
      have hx := hμ x (hsumF x (mem_pel_sum hxy).1)
      have hy := hμ y (hsumF y (mem_pel_sum hxy).2)
      have htμ : t.minCodewordLength = μ := by rw [hom] at hmin; omega
      have hgt := hg t htF htμ
      have hz : F.countP (fun s => t.weight < s.weight) = 0 := by
        rw [Multiset.countP_eq_zero]
        intro s hs hlt
        have := ht_max s hs
        omega
      omega
    · obtain ⟨p0, hp0L, rfl⟩ := Multiset.mem_map.mp hc''
      have hp0 : p0 ∈ ps := Multiset.mem_of_mem_erase hp0L
      obtain ⟨a, d, hpel, ha, had⟩ := pick p0 hp0 hmin (fun s hs => hμ s (hsumF s
        (mem_pel_sum_iff.mpr ⟨p0, hp0, hs⟩)))
      set rest := L.erase p0 with hrest
      have hLr : L = p0 ::ₘ rest := (Multiset.cons_erase hp0L).symm
      have hFeq : F = a ::ₘ t ::ₘ x ::ₘ y ::ₘ d ::ₘ (rest.map pel).sum :=
        F_odd_split hF hpsL hLr hpel
      have haF : a ∈ F := by rw [hFeq]; exact Multiset.mem_cons_self _ _
      have hga := hg a haF ha
      -- `x` and `y` are not heavier than `a`
      have hxy_le : x.weight ≤ a.weight ∧ y.weight ≤ a.weight := by
        have hord := hsym (x, y) hxy p0 hp0L
        have hmn := hxymin p0 hp0
        simp only [PLe] at hord
        try dsimp only at hord
        rcases had with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hle : ((rest.map pel).sum).countP (fun s => a.weight < s.weight) ≤
          2 * rest.countP (fun q => (pnode p0).weight < (pnode q).weight) := by
        apply countP_le_two_mul
        intro q hq hw
        rw [pnode_weight, pnode_weight]
        have hq' : q ∈ ps.erase p0 := by
          rw [hrest, hL, Multiset.erase_comm] at hq
          exact Multiset.mem_of_mem_erase hq
        have hord := hsym p0 hp0 q hq'
        simp only [PLe] at hord
        rcases had with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hF'e : F' = o ::ₘ pnode p0 ::ₘ rest.map pnode := by
        rw [hF']
        show o ::ₘ L.map pnode = _
        rw [hLr, Multiset.map_cons]
      have hpo := ho_heavy p0 hp0
      have hcnt := congrArg (Multiset.countP (fun s => a.weight < s.weight)) hFeq
      simp only [Multiset.countP_cons, lt_irrefl, if_false] at hcnt
      rw [hF'e]
      simp only [Multiset.countP_cons, countP_map_pnode, lt_irrefl, if_false, hpo, if_true]
      have h1 : ¬ a.weight < x.weight := by omega
      have h2 : ¬ a.weight < y.weight := by omega
      simp only [h1, h2, if_false] at hcnt
      split_ifs at hcnt <;> omega

/-! ## New: the smallest depth after the near-equal phase -/

private lemma singleton_case {F : Multiset CodeTree} {T : CodeTree} (hm : F.card = 1)
    (hreach : Relation.ReflTransGen HuffmanStep F {T}) : F = {T} := by
  obtain ⟨c, rfl⟩ := Multiset.card_eq_one.mp hm
  rw [huffman_singleton_eq hreach]

/-- Lower bound: every tree ends at depth at least `log m`. -/
private lemma phase2_ge (T : CodeTree) :
    ∀ (m : ℕ) (F : Multiset CodeTree) (μ : ℕ), F.card = m → 1 ≤ m → NearEq F →
      Relation.ReflTransGen HuffmanStep F {T} → (∀ c ∈ F, μ ≤ c.minCodewordLength) →
      μ + Nat.log 2 m ≤ T.minCodewordLength := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro F μ hm hm1 hne hreach hμ
    by_cases h1 : m = 1
    · subst h1
      rw [singleton_case hm hreach] at hμ
      simpa using hμ T (Multiset.mem_singleton_self T)
    · have hm2 : 2 ≤ F.card := by omega
      obtain ⟨hlog, -⟩ := Sl_facts F.card hm2
      obtain ⟨F', hR, hcard, hne', hreach'⟩ := round_of_nearEq T F hne hm2 hreach
      have := ih (m / 2) (by omega) F' (μ + 1) (by rw [hcard, hm]) (by omega) hne' hreach'
        (round_min_ge hR hμ)
      rw [hm] at hlog
      omega

/-- Upper bound: a tree with fewer than `Sl m` other trees at least as heavy ends at depth
`log m`. -/
private lemma phase2_le (T : CodeTree) :
    ∀ (m : ℕ) (F : Multiset CodeTree) (c : CodeTree), F.card = m → 1 ≤ m → NearEq F →
      Relation.ReflTransGen HuffmanStep F {T} → c ∈ F →
      (F.erase c).countP (fun t => c.weight ≤ t.weight) < Sl m →
      T.minCodewordLength ≤ Nat.log 2 m + c.minCodewordLength := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro F c hm hm1 hne hreach hc hh
    by_cases h1 : m = 1
    · subst h1
      rw [singleton_case hm hreach] at hc
      rw [Multiset.mem_singleton.mp hc]
      simp
    · have hm2 : 2 ≤ F.card := by omega
      obtain ⟨hlog, -⟩ := Sl_facts F.card hm2
      obtain ⟨F', hR, hcard, hne', hreach'⟩ := round_of_nearEq T F hne hm2 hreach
      obtain ⟨c', hc', hmin', -, hh'⟩ := round_le hR hne hm2 hc (by rw [hm]; exact hh)
      have := ih (m / 2) (by omega) F' c' (by rw [hcard, hm]) (by omega) hne' hreach' hc'
        (by rw [← hm]; exact hh')
      rw [hm] at hlog
      omega

/-- Lower bound with one more level: if every tree of smallest depth `μ` has at least `Sl m`
strictly heavier trees, then no tree of depth `μ` ends at the shallowest level. -/
private lemma phase2_gt (T : CodeTree) :
    ∀ (m : ℕ) (F : Multiset CodeTree) (μ : ℕ), F.card = m → 1 ≤ m → NearEq F →
      Relation.ReflTransGen HuffmanStep F {T} → (∀ c ∈ F, μ ≤ c.minCodewordLength) →
      (∀ c ∈ F, c.minCodewordLength = μ → Sl m ≤ F.countP (fun t => c.weight < t.weight)) →
      μ + Nat.log 2 m + 1 ≤ T.minCodewordLength := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro F μ hm hm1 hne hreach hμ hg
    by_cases h1 : m = 1
    · subst h1
      have hF := singleton_case hm hreach
      have hT : T ∈ F := by rw [hF]; exact Multiset.mem_singleton_self T
      have h0 := hμ T hT
      by_contra hlt
      have heq : T.minCodewordLength = μ := by simp at hlt; omega
      have := hg T hT heq
      rw [hF, Sl_one, Multiset.countP_eq_zero.mpr (by
        intro s hs; rw [Multiset.mem_singleton.mp hs]; exact lt_irrefl _)] at this
      omega
    · have hm2 : 2 ≤ F.card := by omega
      obtain ⟨hlog, -⟩ := Sl_facts F.card hm2
      obtain ⟨F', hR, hcard, hne', hreach'⟩ := round_of_nearEq T F hne hm2 hreach
      have hg' := round_gt hR hne hm2 hμ (by rw [hm]; exact hg)
      have := ih (m / 2) (by omega) F' (μ + 1) (by rw [hcard, hm]) (by omega) hne' hreach'
        (round_min_ge hR hμ) (by rw [← hm]; exact hg')
      rw [hm] at hlog
      omega

/-- A tree with fewer than `Sl m` other trees at least as heavy ends at depth exactly `log m`:
all its codeword lengths, shifted by `log m`, are codeword lengths of the final tree. -/
private lemma phase2_sub (T : CodeTree) :
    ∀ (m : ℕ) (F : Multiset CodeTree) (c : CodeTree), F.card = m → 1 ≤ m → NearEq F →
      Relation.ReflTransGen HuffmanStep F {T} → c ∈ F →
      (F.erase c).countP (fun t => c.weight ≤ t.weight) < Sl m →
      ∀ y ∈ c.codewordLengths, y + Nat.log 2 m ∈ T.codewordLengths := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro F c hm hm1 hne hreach hc hh
    by_cases h1 : m = 1
    · subst h1
      rw [singleton_case hm hreach] at hc
      rw [Multiset.mem_singleton.mp hc]
      intro y hy
      simpa using hy
    · have hm2 : 2 ≤ F.card := by omega
      obtain ⟨hlog, -⟩ := Sl_facts F.card hm2
      obtain ⟨F', hR, hcard, hne', hreach'⟩ := round_of_nearEq T F hne hm2 hreach
      obtain ⟨c', hc', -, hsub, hh'⟩ := round_le hR hne hm2 hc (by rw [hm]; exact hh)
      have hih := ih (m / 2) (by omega) F' c' (by rw [hcard, hm]) (by omega) hne' hreach' hc'
        (by rw [← hm]; exact hh')
      rw [hm] at hlog
      intro y hy
      have hy' : y + 1 ∈ c'.codewordLengths := hsub (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
      have := hih (y + 1) hy'
      rw [show y + Nat.log 2 m = y + 1 + Nat.log 2 (m / 2) by omega]
      exact this

/-- Every codeword length lies between the shortest and the longest. -/
private lemma lengths_bounds : ∀ (T : CodeTree), ∀ ℓ ∈ T.codewordLengths,
    T.minCodewordLength ≤ ℓ ∧ ℓ ≤ T.maxCodewordLength
  | leaf _ => by
      intro ℓ h
      simp only [codewordLengths, Finset.mem_singleton] at h
      subst h
      simp [minCodewordLength, maxCodewordLength]
  | node l r => by
      intro ℓ h
      simp only [codewordLengths, Finset.mem_image, Finset.mem_union] at h
      obtain ⟨a, ha, rfl⟩ := h
      simp only [minCodewordLength, maxCodewordLength]
      rcases ha with ha | ha
      · have := lengths_bounds l a ha
        omega
      · have := lengths_bounds r a ha
        omega

private lemma card_of_nogaps (T : CodeTree)
    (h : ∀ ℓ, T.minCodewordLength ≤ ℓ → ℓ ≤ T.maxCodewordLength → ℓ ∈ T.codewordLengths) :
    T.codewordLengths.card = T.maxCodewordLength + 1 - T.minCodewordLength := by
  have : T.codewordLengths = Finset.Icc T.minCodewordLength T.maxCodewordLength := by
    ext ℓ
    constructor
    · intro hl
      have := lengths_bounds T ℓ hl
      simp only [Finset.mem_Icc]
      omega
    · intro hl
      simp only [Finset.mem_Icc] at hl
      exact h ℓ hl.1 hl.2
  rw [this, Nat.card_Icc]

end OMA
namespace OMA

open OMA.S_oeis_a126237
open CodeTree
open Classical

/-! ## Phase 1, existence of runs, uniqueness of forced merges
(adapted from proofs/oeis-a126236.lean, PR #29604 by @thtsben2; `IsPhase1Tree` now also records
that every phase-1 tree has a leaf right below its root) -/

private lemma exists_huffman_of_pos :
    ∀ (m : ℕ) (F : Multiset CodeTree), F.card = m → 1 ≤ m →
      ∃ T : CodeTree, Relation.ReflTransGen HuffmanStep F {T} := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro F hcard hm
    by_cases hm1 : m = 1
    · subst hm1
      obtain ⟨T, rfl⟩ := Multiset.card_eq_one.mp hcard
      exact ⟨T, Relation.ReflTransGen.refl⟩
    · have hm2 : 2 ≤ m := by omega
      have hF0 : F ≠ 0 := by
        intro h
        rw [h, Multiset.card_zero] at hcard
        omega
      obtain ⟨a, haF, ha_min⟩ := multiset_exists_min_weight F hF0
      set F₁ := F.erase a
      have hF₁_card : F₁.card = m - 1 := by
        rw [Multiset.card_erase_of_mem haF, hcard, Nat.pred_eq_sub_one]
      have hF₁0 : F₁ ≠ 0 := by
        intro h
        rw [h, Multiset.card_zero] at hF₁_card
        omega
      obtain ⟨b, hbF₁, hb_min⟩ := multiset_exists_min_weight F₁ hF₁0
      set F₂ := F₁.erase b
      have hF₂_eq : F = a ::ₘ b ::ₘ F₂ := by
        rw [Multiset.cons_erase hbF₁, Multiset.cons_erase haF]
      have ha_le : ∀ t ∈ F₂, a.weight ≤ t.weight := fun t ht =>
        ha_min t (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase ht))
      have hb_le : ∀ t ∈ F₂, b.weight ≤ t.weight := fun t ht =>
        hb_min t (Multiset.mem_of_mem_erase ht)
      have hstep : HuffmanStep F ({node a b} + F₂) := by
        rw [hF₂_eq]
        exact HuffmanStep.merge F₂ a b ha_le hb_le
      have hcard' : ({node a b} + F₂).card = m - 1 := by
        rw [Multiset.card_add, Multiset.card_singleton, Multiset.card_erase_of_mem hbF₁, hF₁_card,
            Nat.pred_eq_sub_one]
        omega
      obtain ⟨T, hT⟩ := ih (m - 1) (by omega) ({node a b} + F₂) hcard' (by omega)
      exact ⟨T, Relation.ReflTransGen.head hstep hT⟩

private lemma huffman_unique_pair {x y : CodeTree} {R F' : Multiset CodeTree}
    (hx : ∀ t ∈ R, x.weight < t.weight)
    (hy : ∀ t ∈ R, y.weight < t.weight)
    (hstep : HuffmanStep (x ::ₘ y ::ₘ R) F') :
    F' = {node x y} + R ∨ F' = {node y x} + R := by
  generalize heq : x ::ₘ y ::ₘ R = src at hstep
  cases hstep with
  | merge G a b ha hb =>
    have ha_mem : a ∈ x ::ₘ y ::ₘ R := by
      rw [heq]; exact Multiset.mem_cons_self a (b ::ₘ G)
    have hb_mem : b ∈ x ::ₘ y ::ₘ R := by
      rw [heq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self b G)
    have hxy_mem : x ∈ a ::ₘ b ::ₘ G ∧ y ∈ a ::ₘ b ::ₘ G := by
      rw [← heq]
      exact ⟨Multiset.mem_cons_self x (y ::ₘ R),
             Multiset.mem_cons_of_mem (Multiset.mem_cons_self y R)⟩
    rcases Multiset.mem_cons.mp ha_mem with hax | ha'
    · subst hax
      have hG : b ::ₘ G = y ::ₘ R := by
        have h1 := congrArg (Multiset.erase · a) heq
        simpa [Multiset.erase_cons_head] using h1.symm
      have hb_mem2 : b ∈ y ::ₘ R := by rw [← hG]; exact Multiset.mem_cons_self b G
      rcases Multiset.mem_cons.mp hb_mem2 with hby | hbR
      · subst hby
        left
        have hGR : G = R := by
          have h1 := congrArg (Multiset.erase · b) hG
          simpa [Multiset.erase_cons_head] using h1
        rw [hGR]
      · exfalso
        have hyG : y ∈ G := by
          have := Multiset.mem_cons.mp (by rw [hG]; exact Multiset.mem_cons_self y R)
          rcases this with hyb | hyG
          · rw [← hyb] at hbR
            exact absurd (hy y hbR) (lt_irrefl _)
          · exact hyG
        exact absurd (hb y hyG) (not_le_of_gt (hy b hbR))
    · rcases Multiset.mem_cons.mp ha' with hay | haR
      · subst hay
        have hG : b ::ₘ G = x ::ₘ R := by
          have h1 : (a ::ₘ b ::ₘ G).erase a = (a ::ₘ x ::ₘ R).erase a := by
            rw [← heq, Multiset.cons_swap x a R]
          simpa [Multiset.erase_cons_head] using h1
        have hb_mem2 : b ∈ x ::ₘ R := by rw [← hG]; exact Multiset.mem_cons_self b G
        rcases Multiset.mem_cons.mp hb_mem2 with hbx | hbR
        · subst hbx
          right
          have hGR : G = R := by
            have h1 := congrArg (Multiset.erase · b) hG
            simpa [Multiset.erase_cons_head] using h1
          rw [hGR]
        · exfalso
          have hxG : x ∈ G := by
            have := Multiset.mem_cons.mp (by rw [hG]; exact Multiset.mem_cons_self x R)
            rcases this with hxb | hxG
            · rw [← hxb] at hbR
              exact absurd (hx x hbR) (lt_irrefl _)
            · exact hxG
          exact absurd (hb x hxG) (not_le_of_gt (hx b hbR))
      · exfalso
        rcases Multiset.mem_cons.mp hxy_mem.1 with hxa | hx'
        · exact absurd (hx a haR) (by rw [hxa]; exact lt_irrefl _)
        · rcases Multiset.mem_cons.mp hx' with hxb | hxG
          · rcases Multiset.mem_cons.mp hxy_mem.2 with hya | hy'
            · exact absurd (hy a haR) (by rw [hya]; exact lt_irrefl _)
            · rcases Multiset.mem_cons.mp hy' with hyb | hyG
              · have hba : b ≠ a := by
                  intro h; have := hx a haR; rw [hxb, h] at this; exact lt_irrefl _ this
                have hb_eq1 : Multiset.count b (x ::ₘ y ::ₘ R) = 2 + Multiset.count b R := by
                  simp [Multiset.count_cons, hxb, hyb]; omega
                have hb_eq2 : Multiset.count b (a ::ₘ b ::ₘ G) = 1 + Multiset.count b G := by
                  simp [Multiset.count_cons, hba]; omega
                have hc := congrArg (Multiset.count b) heq
                have hbG : b ∈ G := Multiset.count_pos.mp (by omega)
                have h1 := ha b hbG
                have h2 := hx a haR
                rw [hxb] at h2
                omega
              · exact absurd (ha y hyG) (not_le_of_gt (hy a haR))
          · exact absurd (ha x hxG) (not_le_of_gt (hx a haR))

private def IsPhase1Tree (j : ℕ) (t : CodeTree) : Prop :=
  t.weight = 3 * j ∧ t.maxCodewordLength ≤ Nat.log 2 j + 1 ∧
    (∀ m, j = 2 ^ m → t.maxCodewordLength = m + 1) ∧ t.minCodewordLength = 1 ∧
    (∀ m, j = 2 ^ m → t.codewordLengths = Finset.Icc 1 (m + 1))

private lemma phase1_reach (n : ℕ) (k : ℕ) (hk : 1 ≤ k) (hn_lo : 3 * 2 ^ (k - 1) ≤ n)
    (T : CodeTree) (hT : IsHuffmanTree n T) :
    ∀ r ≤ 2 ^ (k - 1),
      ∃ (merged : Multiset CodeTree),
        merged.card = r ∧
        (∀ j ∈ Finset.Ico (r + 1) (2 * r + 1),
          ∃ t ∈ merged, IsPhase1Tree j t) ∧
        (∀ t ∈ merged, ∃ j ∈ Finset.Ico (r + 1) (2 * r + 1), IsPhase1Tree j t) ∧
        (∀ j ∈ Finset.Ico (r + 1) (2 * r + 1),
          (merged.filter (fun t => t.weight = 3 * j)).card = 1) ∧
        Relation.ReflTransGen HuffmanStep
          (merged + ((Finset.Icc (3 * r + 1) n).val.map leaf)) {T} := by
  intro r hr
  induction r with
  | zero =>
    refine ⟨0, rfl, ?_, ?_, ?_, ?_⟩
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      omega
    · intro t ht
      simp at ht
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      omega
    · simpa [IsHuffmanTree, initialForest] using hT
  | succ r ih =>
    obtain ⟨merged, hcard, hmem, hall, huniq, hreach⟩ := ih (by omega)
    have hr_bound : 3 * (r + 1) ≤ n :=
      le_trans (Nat.mul_le_mul_left 3 hr) hn_lo
    set leaves := (Finset.Icc (3 * r + 1) n).val.map leaf
    set leaves₁ := (Finset.Icc (3 * r + 3) n).val.map leaf
    have hleaves_split : leaves = leaf (3 * r + 1) ::ₘ leaf (3 * r + 2) ::ₘ leaves₁ := by
      have hsub : Finset.Icc (3 * r + 1) n =
          insert (3 * r + 1) (insert (3 * r + 2) (Finset.Icc (3 * r + 3) n)) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hnot1 : 3 * r + 1 ∉ insert (3 * r + 2) (Finset.Icc (3 * r + 3) n) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hnot2 : 3 * r + 2 ∉ Finset.Icc (3 * r + 3) n := by
        simp only [Finset.mem_Icc]
        omega
      rw [show leaves = (Finset.Icc (3 * r + 1) n).val.map leaf from rfl, hsub,
          Finset.insert_val_of_notMem hnot1, Finset.insert_val_of_notMem hnot2,
          Multiset.map_cons, Multiset.map_cons]
    set R₁ := merged + leaves₁
    have hR₁_gt : ∀ t ∈ R₁, (leaf (3 * r + 2)).weight < t.weight := by
      intro t ht
      rcases Multiset.mem_add.mp ht with htM | htL
      · obtain ⟨j, hj, hjt⟩ := hall t htM
        simp only [Finset.mem_Ico] at hj
        simp only [weight, hjt.1]
        omega
      · simp only [leaves₁, Multiset.mem_map, Finset.mem_val, Finset.mem_Icc] at htL
        obtain ⟨i, hi, rfl⟩ := htL
        simp only [weight]
        omega
    have hR₁_gt1 : ∀ t ∈ R₁, (leaf (3 * r + 1)).weight < t.weight := by
      intro t ht
      have := hR₁_gt t ht
      simp only [weight] at this ⊢
      omega
    have hstep1_cases : ∃ F₁, HuffmanStep (merged + leaves) F₁ ∧
        Relation.ReflTransGen HuffmanStep F₁ {T} := by
      rcases Relation.ReflTransGen.cases_head hreach with heq | h
      · exfalso
        have hc := congrArg Multiset.card heq
        rw [Multiset.card_add, hleaves_split, Multiset.card_cons, Multiset.card_cons,
            Multiset.card_singleton] at hc
        omega
      · exact h
    obtain ⟨F₁, hstep1, hreach1⟩ := hstep1_cases
    have hF₁_eq : F₁ = {node (leaf (3 * r + 1)) (leaf (3 * r + 2))} + R₁ ∨
        F₁ = {node (leaf (3 * r + 2)) (leaf (3 * r + 1))} + R₁ := by
      apply huffman_unique_pair hR₁_gt1 hR₁_gt
      have : merged + leaves = leaf (3 * r + 1) ::ₘ leaf (3 * r + 2) ::ₘ R₁ := by
        rw [hleaves_split]
        simp only [R₁, Multiset.add_cons, Multiset.cons_add, add_comm, add_left_comm, add_assoc]
      rw [← this]
      exact hstep1
    have hF₁_form : ∃ u, IsPhase1Tree (2 * r + 1) u ∧
        u ::ₘ merged + leaves₁ = F₁ := by
      have hu_prop : ∀ a b, (a = leaf (3 * r + 1) ∧ b = leaf (3 * r + 2)) ∨
          (a = leaf (3 * r + 2) ∧ b = leaf (3 * r + 1)) →
          IsPhase1Tree (2 * r + 1) (node a b) := by
        intro a b hab
        have hm_zero : ∀ m, 2 * r + 1 = 2 ^ m → m = 0 := by
          intro m hm
          rcases m with _ | m
          · rfl
          · exfalso; rw [Nat.pow_succ] at hm; omega
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨by simp [weight]; omega, by simp [maxCodewordLength], ?_, by simp [minCodewordLength], ?_⟩
          · intro m hm
            rw [hm_zero m hm]
            simp [maxCodewordLength]
          · intro m hm
            rw [hm_zero m hm]
            simp [codewordLengths]
        · refine ⟨by simp [weight]; omega, by simp [maxCodewordLength], ?_, by simp [minCodewordLength], ?_⟩
          · intro m hm
            rw [hm_zero m hm]
            simp [maxCodewordLength]
          · intro m hm
            rw [hm_zero m hm]
            simp [codewordLengths]
      rcases hF₁_eq with rfl | rfl
      · refine ⟨node (leaf (3 * r + 1)) (leaf (3 * r + 2)), hu_prop _ _ (Or.inl ⟨rfl, rfl⟩), ?_⟩
        simp only [R₁, Multiset.singleton_add, Multiset.cons_add]
      · refine ⟨node (leaf (3 * r + 2)) (leaf (3 * r + 1)), hu_prop _ _ (Or.inr ⟨rfl, rfl⟩), ?_⟩
        simp only [R₁, Multiset.singleton_add, Multiset.cons_add]
    obtain ⟨u, hu_p1, hu_eq⟩ := hF₁_form
    rw [← hu_eq] at hreach1
    -- Step 2: leaf (3*r + 3) and t_{r+1} merge
    have hstep2_exist : ∃ t_rp1 ∈ u ::ₘ merged, IsPhase1Tree (r + 1) t_rp1 ∧
        (∀ s ∈ (u ::ₘ merged).erase t_rp1, ∃ j ∈ Finset.Ico (r + 2) (2 * r + 2), IsPhase1Tree j s) ∧
        ((u ::ₘ merged).erase t_rp1).card = r ∧
        (∀ j ∈ Finset.Ico (r + 2) (2 * r + 2),
          (((u ::ₘ merged).erase t_rp1).filter (fun t => t.weight = 3 * j)).card = 1) := by
      by_cases hr0 : r = 0
      · subst hr0
        have hm0 : merged = 0 := Multiset.card_eq_zero.mp hcard
        subst hm0
        refine ⟨u, Multiset.mem_cons_self _ _, hu_p1, ?_, ?_, ?_⟩
        · intro s hs; rw [Multiset.erase_cons_head] at hs; simp at hs
        · rw [Multiset.erase_cons_head]; simp
        · intro j hj; simp only [Finset.mem_Ico] at hj; omega
      · obtain ⟨t_rp1, ht_rp1_mem, ht_rp1_p1⟩ := hmem (r + 1) (by simp only [Finset.mem_Ico]; omega)
        have hu_ne : u ≠ t_rp1 := by
          intro hus
          have h1 := hu_p1.1
          have h2 := ht_rp1_p1.1
          rw [hus] at h1
          omega
        have her_eq : (u ::ₘ merged).erase t_rp1 = u ::ₘ merged.erase t_rp1 :=
          Multiset.erase_cons_tail _ hu_ne
        refine ⟨t_rp1, Multiset.mem_cons_of_mem ht_rp1_mem, ht_rp1_p1, ?_, ?_, ?_⟩
        · intro s hs
          rw [her_eq] at hs
          rcases Multiset.mem_cons.mp hs with rfl | hsM'
          · exact ⟨2 * r + 1, by simp only [Finset.mem_Ico]; omega, hu_p1⟩
          · obtain ⟨j, hj, hjt⟩ := hall s (Multiset.mem_of_mem_erase hsM')
            simp only [Finset.mem_Ico] at hj
            have hj_ne : j ≠ r + 1 := by
              intro hjeq; subst hjeq
              have hflt := huniq (r + 1) (by simp only [Finset.mem_Ico]; omega)
              have hcard_er : (merged.filter (fun t => t.weight = 3 * (r + 1))).erase t_rp1 =
                  (merged.erase t_rp1).filter (fun t => t.weight = 3 * (r + 1)) := by
                ext y
                by_cases hy : y = t_rp1
                · subst hy; simp [Multiset.count_filter, ht_rp1_p1.1]
                · simp [Multiset.count_filter, Multiset.count_erase_of_ne hy]
              have hcz : ((merged.filter (fun t => t.weight = 3 * (r + 1))).erase t_rp1).card = 0 := by
                rw [Multiset.card_erase_of_mem (Multiset.mem_filter.mpr ⟨ht_rp1_mem, ht_rp1_p1.1⟩),
                    hflt, Nat.pred_eq_sub_one]
              rw [hcard_er, Multiset.card_eq_zero] at hcz
              have : s ∈ (0 : Multiset CodeTree) := by rw [← hcz]; exact Multiset.mem_filter.mpr ⟨hsM', hjt.1⟩
              simp at this
            exact ⟨j, by simp only [Finset.mem_Ico]; omega, hjt⟩
        · rw [her_eq, Multiset.card_cons, Multiset.card_erase_of_mem ht_rp1_mem, hcard,
              Nat.pred_eq_sub_one]
          omega
        · intro j hj
          simp only [Finset.mem_Ico] at hj
          rw [her_eq, Multiset.filter_cons]
          split_ifs with h1
          · have hzero : ((merged.erase t_rp1).filter (fun t => t.weight = 3 * j)).card = 0 := by
              rw [Multiset.card_eq_zero, Multiset.eq_zero_iff_forall_notMem]
              intro t ht
              have := Multiset.mem_filter.mp ht
              obtain ⟨j', hj', htp⟩ := hall t (Multiset.mem_of_mem_erase this.1)
              simp only [Finset.mem_Ico] at hj'
              rw [htp.1] at this
              rw [hu_p1.1] at h1
              omega
            simp [Multiset.card_add, hzero]
          · have hj_lt : j < 2 * r + 1 := by rw [hu_p1.1] at h1; omega
            have hflt := huniq j (by simp only [Finset.mem_Ico]; omega)
            have her_f : (merged.erase t_rp1).filter (fun t => t.weight = 3 * j) =
                merged.filter (fun t => t.weight = 3 * j) := by
              ext y
              by_cases hy : y = t_rp1
              · subst hy; simp [Multiset.count_filter, ht_rp1_p1.1, show 3 * (r + 1) ≠ 3 * j by omega]
              · simp [Multiset.count_filter, Multiset.count_erase_of_ne hy]
            simp [her_f, hflt]
    obtain ⟨t_rp1, ht_rp1_mem, ht_rp1_p1, hrest_all, hrest_card, hrest_uniq⟩ := hstep2_exist
    set rest := (u ::ₘ merged).erase t_rp1
    set leaves₂ := (Finset.Icc (3 * (r + 1) + 1) n).val.map leaf
    have hleaves₁_split : leaves₁ = leaf (3 * r + 3) ::ₘ leaves₂ := by
      have hsub : Finset.Icc (3 * r + 3) n =
          insert (3 * r + 3) (Finset.Icc (3 * (r + 1) + 1) n) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hnot : 3 * r + 3 ∉ Finset.Icc (3 * (r + 1) + 1) n := by
        simp only [Finset.mem_Icc]
        omega
      rw [show leaves₁ = (Finset.Icc (3 * r + 3) n).val.map leaf from rfl, hsub,
          Finset.insert_val_of_notMem hnot, Multiset.map_cons]
    set R₂ := rest + leaves₂
    have hF₁_split : u ::ₘ merged + leaves₁ = t_rp1 ::ₘ leaf (3 * r + 3) ::ₘ R₂ := by
      have hm_eq : u ::ₘ merged = t_rp1 ::ₘ rest := (Multiset.cons_erase ht_rp1_mem).symm
      rw [hleaves₁_split, hm_eq, Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap]
    have hR₂_gt : ∀ s ∈ R₂, 3 * (r + 1) < s.weight := by
      intro s hs
      rcases Multiset.mem_add.mp hs with hsM | hsL
      · obtain ⟨j, hj, hjt⟩ := hrest_all s hsM
        simp only [Finset.mem_Ico] at hj
        rw [hjt.1]; omega
      · simp only [leaves₂, Multiset.mem_map, Finset.mem_val, Finset.mem_Icc] at hsL
        obtain ⟨i, hi, rfl⟩ := hsL
        simp only [weight]; omega
    have hR₂_gt1 : ∀ s ∈ R₂, t_rp1.weight < s.weight := by
      intro s hs
      rw [ht_rp1_p1.1]
      exact hR₂_gt s hs
    have hR₂_gt2 : ∀ s ∈ R₂, (leaf (3 * r + 3)).weight < s.weight := by
      intro s hs
      simp only [weight]
      have := hR₂_gt s hs
      omega
    have hstep2_cases : ∃ F₂, HuffmanStep (t_rp1 ::ₘ leaf (3 * r + 3) ::ₘ R₂) F₂ ∧
        Relation.ReflTransGen HuffmanStep F₂ {T} := by
      rw [hF₁_split] at hreach1
      rcases Relation.ReflTransGen.cases_head hreach1 with heq | h
      · exfalso
        have hc := congrArg Multiset.card heq
        simp only [Multiset.card_cons, Multiset.card_singleton] at hc
        omega
      · exact h
    obtain ⟨F₂, hstep2, hreach2⟩ := hstep2_cases
    have hF₂_eq : F₂ = {node t_rp1 (leaf (3 * r + 3))} + R₂ ∨
        F₂ = {node (leaf (3 * r + 3)) t_rp1} + R₂ :=
      huffman_unique_pair hR₂_gt1 hR₂_gt2 hstep2
    have hlpow : ∀ u : CodeTree, (u = node t_rp1 (leaf (3 * r + 3)) ∨ u = node (leaf (3 * r + 3)) t_rp1) →
        ∀ m, 2 * (r + 1) = 2 ^ m → u.codewordLengths = Finset.Icc 1 (m + 1) := by
      intro u hu m hm
      have hr1_pow : r + 1 = 2 ^ (m - 1) := by
        rcases m with _ | m
        · simp at hm
        · simp only [Nat.succ_sub_one]
          rw [Nat.pow_succ] at hm
          omega
      have hm1 : 1 ≤ m := by
        rcases m with _ | m
        · simp at hm
        · omega
      have ht := ht_rp1_p1.2.2.2.2 (m - 1) hr1_pow
      rcases hu with rfl | rfl
      · ext x
        simp only [codewordLengths, Finset.mem_image, Finset.mem_union, ht, Finset.mem_Icc,
          Finset.mem_singleton]
        constructor
        · rintro ⟨a, ha, rfl⟩
          omega
        · intro hx
          exact ⟨x - 1, by omega, by omega⟩
      · ext x
        simp only [codewordLengths, Finset.mem_image, Finset.mem_union, ht, Finset.mem_Icc,
          Finset.mem_singleton]
        constructor
        · rintro ⟨a, ha, rfl⟩
          omega
        · intro hx
          exact ⟨x - 1, by omega, by omega⟩
    have hv_prop : ∀ a b, (a = t_rp1 ∧ b = leaf (3 * r + 3)) ∨
        (a = leaf (3 * r + 3) ∧ b = t_rp1) →
        IsPhase1Tree (2 * (r + 1)) (node a b) := by
      intro a b hab
      have hlog : Nat.log 2 (2 * (r + 1)) = Nat.log 2 (r + 1) + 1 := by
        rw [Nat.mul_comm 2 (r + 1), Nat.log_mul_base (by norm_num) (by omega)]
      have hmax_le : max t_rp1.maxCodewordLength 0 + 1 ≤ Nat.log 2 (2 * (r + 1)) + 1 := by
        rw [Nat.max_zero, hlog]
        exact Nat.add_le_add_right ht_rp1_p1.2.1 1
      have hpow : ∀ m, 2 * (r + 1) = 2 ^ m →
          max t_rp1.maxCodewordLength 0 + 1 = m + 1 := by
        intro m hm
        have hm1 : 1 ≤ m := by
          rcases m with _ | m
          · simp at hm
          · omega
        have hr1_pow : r + 1 = 2 ^ (m - 1) := by
          rcases m with _ | m
          · simp at hm
          · simp only [Nat.succ_sub_one]
            rw [Nat.pow_succ] at hm
            omega
        rw [Nat.max_zero, ht_rp1_p1.2.2.1 (m - 1) hr1_pow, Nat.sub_add_cancel hm1]
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨?_, hmax_le, hpow, by simp [minCodewordLength], hlpow _ (Or.inl rfl)⟩
        simp only [weight, ht_rp1_p1.1]
        omega
      · refine ⟨?_, ?_, ?_, by simp [minCodewordLength], hlpow _ (Or.inr rfl)⟩
        · simp only [weight, ht_rp1_p1.1]
          omega
        · simpa [maxCodewordLength, Nat.max_comm] using hmax_le
        · intro m hm
          simpa [maxCodewordLength, Nat.max_comm] using hpow m hm
    have hF₂_form : ∃ v, IsPhase1Tree (2 * (r + 1)) v ∧
        (v ::ₘ rest) + leaves₂ = F₂ := by
      rcases hF₂_eq with rfl | rfl
      · refine ⟨node t_rp1 (leaf (3 * r + 3)), hv_prop _ _ (Or.inl ⟨rfl, rfl⟩), ?_⟩
        simp only [R₂, Multiset.singleton_add, Multiset.cons_add]
      · refine ⟨node (leaf (3 * r + 3)) t_rp1, hv_prop _ _ (Or.inr ⟨rfl, rfl⟩), ?_⟩
        simp only [R₂, Multiset.singleton_add, Multiset.cons_add]
    obtain ⟨v, hv_p1, hv_eq⟩ := hF₂_form
    rw [← hv_eq] at hreach2
    refine ⟨v ::ₘ rest, ?_, ?_, ?_, ?_, hreach2⟩
    · rw [Multiset.card_cons, hrest_card]
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      by_cases hj2 : j = 2 * r + 2
      · rw [hj2]
        exact ⟨v, Multiset.mem_cons_self v _, by simpa [Nat.mul_add] using hv_p1⟩
      · by_cases hj1 : j = 2 * r + 1
        · subst hj1
          have hne_u : u ≠ t_rp1 := by
            intro hus
            have h1 := hu_p1.1
            have h2 := ht_rp1_p1.1
            rw [hus] at h1
            omega
          exact ⟨u, Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne hne_u).mpr
            (Multiset.mem_cons_self _ _)), hu_p1⟩
        · obtain ⟨t, ht, htp⟩ := hmem j (by simp only [Finset.mem_Ico]; omega)
          have ht_ne : t ≠ t_rp1 := by
            intro heq; subst heq
            have : 3 * j = 3 * (r + 1) := by rw [← htp.1, ht_rp1_p1.1]
            omega
          exact ⟨t, Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne ht_ne).mpr
            (Multiset.mem_cons_of_mem ht)), htp⟩
    · intro t ht
      rcases Multiset.mem_cons.mp ht with rfl | ht'
      · exact ⟨2 * r + 2, by simp only [Finset.mem_Ico]; omega, by simpa [Nat.mul_add] using hv_p1⟩
      · obtain ⟨j, hj, htp⟩ := hrest_all t ht'
        simp only [Finset.mem_Ico] at hj
        exact ⟨j, by simp only [Finset.mem_Ico]; omega, htp⟩
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      have hv_w : v.weight = 3 * (2 * r + 2) := by rw [hv_p1.1]; omega
      rw [Multiset.filter_cons]
      split_ifs with h1
      · have hzero : (rest.filter (fun t => t.weight = 3 * j)).card = 0 := by
          rw [Multiset.card_eq_zero, Multiset.eq_zero_iff_forall_notMem]
          intro t ht
          have := Multiset.mem_filter.mp ht
          obtain ⟨j', hj', htp⟩ := hrest_all t this.1
          simp only [Finset.mem_Ico] at hj'
          rw [htp.1] at this
          rw [hv_w] at h1
          omega
        simp [hzero]
      · have hj_lt : j < 2 * r + 2 := by rw [hv_w] at h1; omega
        simp [hrest_uniq j (by simp only [Finset.mem_Ico]; omega)]

private lemma floor_logb_two_thirds (n : ℕ) (hn : 2 ≤ n) :
    ⌊Real.logb 2 ((2 * (n : ℝ)) / 3)⌋ = (Nat.log 2 (2 * n / 3) : ℤ) := by
  rw [Int.floor_eq_iff]
  set q := 2 * n / 3
  have hq : 1 ≤ q := by omega
  have hlo : (q : ℝ) ≤ 2 * (n : ℝ) / 3 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self (2 * n) 3
  have hhi : 2 * (n : ℝ) / 3 < (q : ℝ) + 1 := by
    rw [div_lt_iff₀ (by norm_num)]
    have : 2 * n < (q + 1) * 3 := by omega
    exact_mod_cast this
  constructor
  · have h1 : (2 : ℝ) ^ Nat.log 2 q ≤ 2 * (n : ℝ) / 3 := by
      have hp : 2 ^ Nat.log 2 q ≤ q := Nat.pow_log_le_self 2 (by omega)
      have hp' : (2 : ℝ) ^ Nat.log 2 q ≤ (q : ℝ) := by exact_mod_cast hp
      exact le_trans hp' hlo
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    simpa [Real.rpow_natCast] using h1
  · have hp : q < 2 ^ (Nat.log 2 q + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
    have hp_le : q + 1 ≤ 2 ^ (Nat.log 2 q + 1) := hp
    have h2 : 2 * (n : ℝ) / 3 < (2 : ℝ) ^ (Nat.log 2 q + 1) :=
      lt_of_lt_of_le hhi (by exact_mod_cast hp_le)
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)]
    simpa [← Real.rpow_natCast] using h2


/-! ## The longest codeword in the near-equal phase (from proofs/oeis-a126236.lean, PR #29604) -/

private def Phase2Inv (D : ℕ) (F : Multiset CodeTree) : Prop :=
  1 ≤ F.card ∧
  (∃ t_max ∈ F, t_max.maxCodewordLength = D ∧
    ∀ s ∈ F.erase t_max, s.maxCodewordLength < D ∧ s.weight < t_max.weight) ∧
  (∀ s ∈ F, ∀ t ∈ F, s.weight < 2 * t.weight)

private def RoundInv (D M : ℕ) (t_max : CodeTree) (O N : Multiset CodeTree) : Prop :=
  0 < M ∧
  (∀ s ∈ O, M ≤ s.weight ∧ s.weight < 2 * M) ∧
  (∀ s ∈ N, 2 * M ≤ s.weight ∧ s.weight < 4 * M) ∧
  (∀ s ∈ O, s.maxCodewordLength ≤ D) ∧
  (∀ s ∈ N, s.maxCodewordLength ≤ D) ∧
  (∀ s ∈ N, ∀ x ∈ O, s.weight ≤ 2 * x.weight) ∧
  t_max ∈ O ∧ t_max.maxCodewordLength = D ∧
  (∀ s ∈ O.erase t_max, s.maxCodewordLength < D ∧ s.weight < t_max.weight)


private lemma round_step (D M : ℕ) (T : CodeTree) :
    ∀ (k : ℕ) (t_max : CodeTree) (O N : Multiset CodeTree),
      O.card = k →
      1 ≤ k →
      2 ≤ O.card + N.card →
      RoundInv D M t_max O N →
      Relation.ReflTransGen HuffmanStep (O + N) {T} →
      ∃ F' : Multiset CodeTree,
        F'.card = O.card / 2 + N.card ∧
        Phase2Inv (D + 1) F' ∧
        Relation.ReflTransGen HuffmanStep F' {T} := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro t_max O N hk hk1 hcard hinv hreach
    rcases hinv with ⟨hM, hO_w, hN_w, hO_d, hN_d, hN_le, htO, ht_d, hO_lt⟩
    have hstep_cases : ∃ F₁, HuffmanStep (O + N) F₁ ∧
        Relation.ReflTransGen HuffmanStep F₁ {T} := by
      rcases Relation.ReflTransGen.cases_head hreach with heq | h
      · exfalso
        have hc := congrArg Multiset.card heq
        rw [Multiset.card_add, Multiset.card_singleton] at hc
        omega
      · exact h
    obtain ⟨F₁, hstep, hreach1⟩ := hstep_cases
    by_cases hk2 : k = 1
    · subst hk2
      have hO_eq : O = {t_max} := by
        obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hk
        rw [hx] at htO
        rw [hx, Multiset.mem_singleton.mp htO]
      subst hO_eq
      have hN_pos : 1 ≤ N.card := by simp only [Multiset.card_singleton] at hcard; omega
      obtain ⟨b, hbN, hF₁_or, hb_min⟩ :=
        huffman_pick_one_O (hO_w t_max (Multiset.mem_singleton_self t_max)).2
          (fun s hs => (hN_w s hs).1) hN_pos hstep
      have hnode_eq : ∀ u v, (u = t_max ∧ v = b) ∨ (u = b ∧ v = t_max) →
          (node u v).maxCodewordLength = D + 1 ∧
          (∀ s ∈ ({node u v} + N.erase b).erase (node u v),
            s.maxCodewordLength < D + 1 ∧ s.weight < (node u v).weight) ∧
          (∀ s ∈ {node u v} + N.erase b, ∀ t ∈ {node u v} + N.erase b, s.weight < 2 * t.weight) := by
        intro u v huv
        have hb_w := hN_w b hbN
        have ht_w := hO_w t_max (Multiset.mem_singleton_self t_max)
        have hlen : (node u v).maxCodewordLength = D + 1 := by
          rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [hu, hv]; simp only [maxCodewordLength, ht_d]; have := hN_d b hbN; omega
          · rw [hu, hv]; simp only [maxCodewordLength, ht_d]; have := hN_d b hbN; omega
        have hw_uv : (node u v).weight = t_max.weight + b.weight := by
          rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [hu, hv]; simp [weight]
          · rw [hu, hv]; simp [weight, add_comm]
        refine ⟨hlen, ?_, ?_⟩
        · intro s hs
          rw [Multiset.singleton_add, Multiset.erase_cons_head] at hs
          have hsN := Multiset.mem_of_mem_erase hs
          refine ⟨by have := hN_d s hsN; omega, ?_⟩
          have hs_le := hN_le s hsN t_max (Multiset.mem_singleton_self t_max)
          rw [hw_uv]
          omega
        · intro s hs t ht
          have hbound : ∀ x ∈ {node u v} + N.erase b,
              b.weight ≤ x.weight ∧ x.weight < 2 * b.weight := by
            intro x hx
            rcases Multiset.mem_add.mp hx with hx1 | hx2
            · rw [Multiset.mem_singleton.mp hx1, hw_uv]
              omega
            · have hxN := Multiset.mem_of_mem_erase hx2
              refine ⟨hb_min x hx2, ?_⟩
              have hx_w := hN_w x hxN
              omega
          have hs_b := hbound s hs
          have ht_b := hbound t ht
          omega
      rcases hF₁_or with rfl | rfl
      · obtain ⟨hlen, hlt, hw2⟩ := hnode_eq t_max b (Or.inl ⟨rfl, rfl⟩)
        refine ⟨{node t_max b} + N.erase b, ?_, ?_, hreach1⟩
        · rw [Multiset.card_singleton, Multiset.card_add, Multiset.card_singleton,
              Multiset.card_erase_of_mem hbN, Nat.pred_eq_sub_one]
          omega
        · refine ⟨?_, ⟨node t_max b, Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _)),
            hlen, hlt⟩, hw2⟩
          rw [Multiset.card_add, Multiset.card_singleton]; omega
      · obtain ⟨hlen, hlt, hw2⟩ := hnode_eq b t_max (Or.inr ⟨rfl, rfl⟩)
        refine ⟨{node b t_max} + N.erase b, ?_, ?_, hreach1⟩
        · rw [Multiset.card_singleton, Multiset.card_add, Multiset.card_singleton,
              Multiset.card_erase_of_mem hbN, Nat.pred_eq_sub_one]
          omega
        · refine ⟨?_, ⟨node b t_max, Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _)),
            hlen, hlt⟩, hw2⟩
          rw [Multiset.card_add, Multiset.card_singleton]; omega
    · have hk_ge2 : 2 ≤ O.card := by omega
      obtain ⟨a, b, R, hO_eq, hF₁_eq, hR_le, hN_le_ab⟩ :=
        huffman_pick_from_O (fun s hs => (hO_w s hs).2) (fun s hs => (hN_w s hs).1) hk_ge2 hstep
      rw [hF₁_eq] at hreach1
      by_cases hk2_eq : k = 2
      · have hR0 : R = 0 := by
          have hc := congrArg Multiset.card hO_eq
          simp only [Multiset.card_cons] at hc
          rw [hk, hk2_eq] at hc
          exact Multiset.card_eq_zero.mp (by omega)
        subst hR0
        have ht_ab : (a = t_max ∧ b ∈ O.erase t_max) ∨ (b = t_max ∧ a ∈ O.erase t_max) := by
          rw [hO_eq] at htO ⊢
          rcases Multiset.mem_cons.mp htO with rfl | hb_eq
          · left; exact ⟨rfl, by rw [Multiset.erase_cons_head]; simp⟩
          · right
            obtain rfl := Multiset.mem_singleton.mp hb_eq
            exact ⟨rfl, by rw [Multiset.cons_swap, Multiset.erase_cons_head]; simp⟩
        have ha_w := hO_w a (by rw [hO_eq]; exact Multiset.mem_cons_self _ _)
        have hb_w := hO_w b (by rw [hO_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
        have ha_d := hO_d a (by rw [hO_eq]; exact Multiset.mem_cons_self _ _)
        have hb_d := hO_d b (by rw [hO_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
        have hlen : (node a b).maxCodewordLength = D + 1 := by
          rcases ht_ab with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · simp only [maxCodewordLength, ht_d]; omega
          · simp only [maxCodewordLength, ht_d]; omega
        refine ⟨{node a b} + N, ?_, ?_, ?_⟩
        · rw [hk, hk2_eq, Multiset.card_add, Multiset.card_singleton]
        · refine ⟨by rw [Multiset.card_add, Multiset.card_singleton]; omega,
            ⟨node a b, Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _)), hlen, ?_⟩, ?_⟩
          · intro s hs
            rw [Multiset.singleton_add, Multiset.erase_cons_head] at hs
            refine ⟨by have := hN_d s hs; omega, ?_⟩
            simp only [weight]
            rcases ht_ab with ⟨rfl, hb_er⟩ | ⟨rfl, ha_er⟩
            · have hs_le := hN_le s hs b (by rw [hO_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
              have hlt := (hO_lt b hb_er).2
              omega
            · have hs_le := hN_le s hs a (by rw [hO_eq]; exact Multiset.mem_cons_self _ _)
              have hlt := (hO_lt a ha_er).2
              omega
          · intro s hs t ht
            have hbound : ∀ x ∈ {node a b} + N, 2 * M ≤ x.weight ∧ x.weight < 4 * M := by
              intro x hx
              rcases Multiset.mem_add.mp hx with hx1 | hxN
              · rw [Multiset.mem_singleton.mp hx1, weight]; omega
              · exact hN_w x hxN
            have := hbound s hs
            have := hbound t ht
            omega
        · simpa using hreach1
      · have hR_card : R.card = k - 2 := by
          have hc := congrArg Multiset.card hO_eq
          simp only [Multiset.card_cons] at hc
          omega
        have hR_pos : 1 ≤ R.card := by omega
        have htR : t_max ∈ R := by
          have hmem : t_max ∈ a ::ₘ b ::ₘ R := by rw [← hO_eq]; exact htO
          rcases Multiset.mem_cons.mp hmem with rfl | ht'
          · exfalso
            obtain ⟨x, hxR⟩ := Multiset.card_pos_iff_exists_mem.mp hR_pos
            have hx_er : x ∈ O.erase t_max := by
              rw [hO_eq, Multiset.erase_cons_head]
              exact Multiset.mem_cons_of_mem hxR
            exact absurd (hO_lt x hx_er).2 (not_lt_of_ge (hR_le x hxR).1)
          · rcases Multiset.mem_cons.mp ht' with rfl | htR
            · exfalso
              obtain ⟨x, hxR⟩ := Multiset.card_pos_iff_exists_mem.mp hR_pos
              have hx_er : x ∈ O.erase t_max := by
                rw [hO_eq, Multiset.cons_swap, Multiset.erase_cons_head]
                exact Multiset.mem_cons_of_mem hxR
              exact absurd (hO_lt x hx_er).2 (not_lt_of_ge (hR_le x hxR).2)
            · exact htR
        have haO : a ∈ O := by rw [hO_eq]; exact Multiset.mem_cons_self _ _
        have hbO : b ∈ O := by rw [hO_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
        have hinv' : RoundInv D M t_max R ({node a b} + N) := by
          refine ⟨hM, ?_, ?_, ?_, ?_, ?_, htR, ht_d, ?_⟩
          · intro s hsR; exact hO_w s (by rw [hO_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hsR))
          · intro s hsN'
            rcases Multiset.mem_add.mp hsN' with hs1 | hsN
            · rw [Multiset.mem_singleton.mp hs1, weight]
              have := hO_w a haO; have := hO_w b hbO; omega
            · exact hN_w s hsN
          · intro s hsR; exact hO_d s (by rw [hO_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hsR))
          · intro s hsN'
            rcases Multiset.mem_add.mp hsN' with hs1 | hsN
            · rw [Multiset.mem_singleton.mp hs1, maxCodewordLength]
              have ha_ne : a ≠ t_max := by
                intro heq; rw [heq] at hR_le
                obtain ⟨x, hxR⟩ := Multiset.card_pos_iff_exists_mem.mp hR_pos
                have hx_er : x ∈ O.erase t_max := by
                  rw [hO_eq, ← heq, Multiset.erase_cons_head]; exact Multiset.mem_cons_of_mem hxR
                exact absurd (hO_lt x hx_er).2 (not_lt_of_ge (hR_le x hxR).1)
              have hb_ne : b ≠ t_max := by
                intro heq; rw [heq] at hR_le
                obtain ⟨x, hxR⟩ := Multiset.card_pos_iff_exists_mem.mp hR_pos
                have hx_er : x ∈ O.erase t_max := by
                  rw [hO_eq, ← heq, Multiset.cons_swap, Multiset.erase_cons_head]; exact Multiset.mem_cons_of_mem hxR
                exact absurd (hO_lt x hx_er).2 (not_lt_of_ge (hR_le x hxR).2)
              have ha_d_lt := (hO_lt a ((Multiset.mem_erase_of_ne ha_ne).mpr haO)).1
              have hb_d_lt := (hO_lt b ((Multiset.mem_erase_of_ne hb_ne).mpr hbO)).1
              omega
            · exact hN_d s hsN
          · intro s hsN' x hxR
            rcases Multiset.mem_add.mp hsN' with hs1 | hsN
            · rw [Multiset.mem_singleton.mp hs1, weight]
              have := hR_le x hxR; omega
            · exact hN_le s hsN x (by rw [hO_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hxR))
          · intro s hsR_er
            apply hO_lt s
            rw [hO_eq]
            have : s ∈ (a ::ₘ b ::ₘ R).erase t_max := by
              rw [Multiset.erase_cons_tail _ (by
                intro heq
                rw [heq] at hR_le
                obtain ⟨x, hxR⟩ := Multiset.card_pos_iff_exists_mem.mp hR_pos
                have hx_er : x ∈ O.erase t_max := by
                  rw [hO_eq, ← heq, Multiset.erase_cons_head]
                  exact Multiset.mem_cons_of_mem hxR
                exact absurd (hO_lt x hx_er).2 (not_lt_of_ge (hR_le x hxR).1))]
              rw [Multiset.erase_cons_tail _ (by
                intro heq
                rw [heq] at hR_le
                obtain ⟨x, hxR⟩ := Multiset.card_pos_iff_exists_mem.mp hR_pos
                have hx_er : x ∈ O.erase t_max := by
                  rw [hO_eq, ← heq, Multiset.cons_swap, Multiset.erase_cons_head]
                  exact Multiset.mem_cons_of_mem hxR
                exact absurd (hO_lt x hx_er).2 (not_lt_of_ge (hR_le x hxR).2))]
              exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hsR_er)
            exact this
        have hreach1' : Relation.ReflTransGen HuffmanStep (R + ({node a b} + N)) {T} := by
          simpa [add_comm, add_left_comm, add_assoc] using hreach1
        obtain ⟨F', hF'_card, hF'_inv, hF'_reach⟩ :=
          ih (k - 2) (by omega) t_max R ({node a b} + N) hR_card (by omega)
            (by rw [Multiset.card_add, Multiset.card_singleton]; omega) hinv' hreach1'
        refine ⟨F', ?_, hF'_inv, hF'_reach⟩
        rw [hF'_card, hR_card, hk, Multiset.card_add, Multiset.card_singleton]
        omega

private lemma phase2_eval (T : CodeTree) :
    ∀ (m D : ℕ) (F : Multiset CodeTree),
      F.card = m →
      Phase2Inv D F →
      Relation.ReflTransGen HuffmanStep F {T} →
      T.maxCodewordLength = D + Nat.log 2 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro D F hm hinv hreach
    rcases hinv with ⟨hm1, ⟨t_max, htF, ht_d, hF_lt⟩, hF_w2⟩
    by_cases hm_eq : m = 1
    · subst hm_eq
      obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp hm
      rw [Multiset.mem_singleton.mp htF] at ht_d
      rw [← huffman_singleton_eq hreach, ht_d]
      simp
    · have hm2 : 2 ≤ m := by omega
      have hF0 : F ≠ 0 := by
        intro h; rw [h, Multiset.card_zero] at hm; omega
      obtain ⟨w_min, hwF, hw_min⟩ := multiset_exists_min_weight F hF0
      have hM_pos : 0 < w_min.weight := by
        have := hF_w2 w_min hwF w_min hwF
        omega
      have hRinv : RoundInv D w_min.weight t_max F 0 := by
        refine ⟨hM_pos, ?_, by simp, ?_, by simp, by simp, htF, ht_d, hF_lt⟩
        · intro s hs; exact ⟨hw_min s hs, hF_w2 s hs w_min hwF⟩
        · intro s hs
          by_cases hst : s = t_max
          · subst hst; omega
          · have hmem : s ∈ F.erase t_max := (Multiset.mem_erase_of_ne hst).mpr hs
            exact le_of_lt (hF_lt s hmem).1
      obtain ⟨F', hF'_card, hF'_inv, hF'_reach⟩ :=
        round_step D w_min.weight T m t_max F 0 hm (by omega) (by rw [Multiset.card_zero, add_zero]; omega)
          hRinv (by simpa using hreach)
      rw [Multiset.card_zero, add_zero, hm] at hF'_card
      have hres := ih (m / 2) (Nat.div_lt_self (by omega) (by norm_num)) (D + 1) F' hF'_card hF'_inv hF'_reach
      have hlog : Nat.log 2 m = Nat.log 2 (m / 2) + 1 :=
        Nat.log_of_one_lt_of_le (by norm_num) hm2
      rw [hres, hlog]
      omega

/-! ## New: counting phase-1 trees by weight -/

private lemma merged_weights (merged : Multiset CodeTree) (r : ℕ)
    (hall : ∀ t ∈ merged, ∃ j ∈ Finset.Ico (r + 1) (2 * r + 1), IsPhase1Tree j t)
    (huniq : ∀ j ∈ Finset.Ico (r + 1) (2 * r + 1),
      (merged.filter (fun t => t.weight = 3 * j)).card = 1) :
    merged.map weight = (Finset.Ico (r + 1) (2 * r + 1)).val.map (fun j => 3 * j) := by
  ext w
  rw [Multiset.count_map, Multiset.count_map]
  by_cases hw : ∃ j ∈ Finset.Ico (r + 1) (2 * r + 1), w = 3 * j
  · obtain ⟨j, hj, rfl⟩ := hw
    have h1 : merged.filter (fun t => 3 * j = t.weight) =
        merged.filter (fun t => t.weight = 3 * j) :=
      Multiset.filter_congr (fun t _ => eq_comm)
    have h2 : (Finset.Ico (r + 1) (2 * r + 1)).val.filter (fun i => 3 * j = 3 * i) =
        (Finset.Ico (r + 1) (2 * r + 1)).val.filter (fun i => j = i) :=
      Multiset.filter_congr (fun i _ => by omega)
    rw [h1, huniq j hj, h2, ← Multiset.count_eq_card_filter_eq,
      Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_val.mpr hj)]
  · have h1 : merged.filter (fun t => w = t.weight) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro t ht hwt
      obtain ⟨j, hj, hjt⟩ := hall t ht
      exact hw ⟨j, hj, by rw [hwt, hjt.1]⟩
    have h2 : (Finset.Ico (r + 1) (2 * r + 1)).val.filter (fun i => w = 3 * i) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro i hi hwi
      exact hw ⟨i, Finset.mem_val.mp hi, hwi⟩
    rw [h1, h2]
    simp

private lemma countP_merged (merged : Multiset CodeTree) (r : ℕ)
    (hw : merged.map weight = (Finset.Ico (r + 1) (2 * r + 1)).val.map (fun j => 3 * j))
    (P : ℕ → Prop) [DecidablePred P] :
    merged.countP (fun t => P t.weight) =
      ((Finset.Ico (r + 1) (2 * r + 1)).filter (fun j => P (3 * j))).card := by
  have h1 : merged.countP (fun t => P t.weight) = (merged.map weight).countP P := by
    rw [Multiset.countP_map, Multiset.countP_eq_card_filter]
  rw [h1, hw, Multiset.countP_map, Finset.card_def, Finset.filter_val]

private lemma card_Ico_filter_le (a b c : ℕ) :
    ((Finset.Ico a b).filter (fun j => c ≤ j)).card = b - max a c := by
  have : (Finset.Ico a b).filter (fun j => c ≤ j) = Finset.Ico (max a c) b := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [this, Nat.card_Ico]

/-- The number of phase-1 trees of weight at least `w`. -/
private lemma count_ge (merged : Multiset CodeTree) (r w : ℕ)
    (hw : merged.map weight = (Finset.Ico (r + 1) (2 * r + 1)).val.map (fun j => 3 * j)) :
    merged.countP (fun t => w ≤ t.weight) = 2 * r + 1 - max (r + 1) ((w + 2) / 3) := by
  rw [countP_merged merged r hw (fun x => w ≤ x)]
  have : (Finset.Ico (r + 1) (2 * r + 1)).filter (fun j => w ≤ 3 * j) =
      (Finset.Ico (r + 1) (2 * r + 1)).filter (fun j => (w + 2) / 3 ≤ j) :=
    Finset.filter_congr (fun j _ => by omega)
  rw [this, card_Ico_filter_le]

/-- The number of phase-1 trees of weight more than `w`. -/
private lemma count_gt (merged : Multiset CodeTree) (r w : ℕ)
    (hw : merged.map weight = (Finset.Ico (r + 1) (2 * r + 1)).val.map (fun j => 3 * j)) :
    merged.countP (fun t => w < t.weight) = 2 * r + 1 - max (r + 1) (w / 3 + 1) := by
  rw [countP_merged merged r hw (fun x => w < x)]
  have : (Finset.Ico (r + 1) (2 * r + 1)).filter (fun j => w < 3 * j) =
      (Finset.Ico (r + 1) (2 * r + 1)).filter (fun j => w / 3 + 1 ≤ j) :=
    Finset.filter_congr (fun j _ => by omega)
  rw [this, card_Ico_filter_le]

private lemma Sl_pos (m : ℕ) : 1 ≤ Sl m := by
  have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
  unfold Sl
  omega

/-! ## New: no gaps, and the number of distinct codeword lengths -/

private lemma nat_log_eq {x m : ℕ} (h1 : 2 ^ m ≤ x) (h2 : x < 2 ^ (m + 1)) : Nat.log 2 x = m :=
  Nat.log_eq_of_pow_le_of_lt_pow h1 h2

private lemma main_facts (n : ℕ) (hn : 2 ≤ n) (T : CodeTree) (hT : IsHuffmanTree n T) :
    (∀ ℓ : ℕ, T.minCodewordLength ≤ ℓ → ℓ ≤ T.maxCodewordLength → ℓ ∈ T.codewordLengths) ∧
    T.codewordLengths.card - 1 =
      if (∃ k : ℕ, n + 1 = 3 * 2 ^ k) then Nat.log 2 n - 1 else Nat.log 2 n := by
  by_cases hn2 : n = 2
  · subst hn2
    have hinit : initialForest 2 = leaf 1 ::ₘ leaf 2 ::ₘ 0 := by
      have hcc : Finset.Icc 1 2 = insert 1 {2} := by decide
      rw [initialForest, hcc, Finset.insert_val_of_notMem (by decide), Multiset.map_cons]
      simp
    rw [IsHuffmanTree, hinit] at hT
    have hstep_cases : ∃ F₁, HuffmanStep (leaf 1 ::ₘ leaf 2 ::ₘ 0) F₁ ∧
        Relation.ReflTransGen HuffmanStep F₁ {T} := by
      rcases Relation.ReflTransGen.cases_head hT with heq | h
      · exfalso
        have hc := congrArg Multiset.card heq
        simp at hc
      · exact h
    obtain ⟨F₁, hstep, hreach1⟩ := hstep_cases
    have hF₁ : F₁ = {node (leaf 1) (leaf 2)} ∨ F₁ = {node (leaf 2) (leaf 1)} := by
      rcases huffman_unique_pair (by simp) (by simp) hstep with h1 | h1
      · left; simpa using h1
      · right; simpa using h1
    have hl2 : Nat.log 2 2 = 1 := nat_log_eq (by norm_num) (by norm_num)
    have hT' : T = node (leaf 1) (leaf 2) ∨ T = node (leaf 2) (leaf 1) := by
      rcases hF₁ with rfl | rfl
      · left; exact (huffman_singleton_eq hreach1).symm
      · right; exact (huffman_singleton_eq hreach1).symm
    rw [if_pos ⟨0, by norm_num⟩, hl2]
    rcases hT' with rfl | rfl
    · refine ⟨?_, by simp [codewordLengths]⟩
      intro ℓ h1 h2
      simp only [minCodewordLength, maxCodewordLength] at h1 h2
      have : ℓ = 1 := by omega
      subst this
      simp [codewordLengths]
    · refine ⟨?_, by simp [codewordLengths]⟩
      intro ℓ h1 h2
      simp only [minCodewordLength, maxCodewordLength] at h1 h2
      have : ℓ = 1 := by omega
      subst this
      simp [codewordLengths]
  · have hn3 : 3 ≤ n := by omega
    set k := Nat.log 2 (2 * n / 3)
    have hk1 : 1 ≤ k := by
      have : 2 ≤ 2 * n / 3 := by omega
      exact Nat.le_log_of_pow_le (by norm_num) (by simpa using this)
    have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1, Nat.pow_succ]
      omega
    have hk_lo : 3 * 2 ^ (k - 1) ≤ n := by
      have hp : 2 ^ k ≤ 2 * n / 3 := Nat.pow_log_le_self 2 (by omega)
      have h1 : 3 * 2 ^ k ≤ 2 * n := by omega
      omega
    have hk_hi : n < 3 * 2 ^ k := by
      have hp : 2 * n / 3 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (2 * n / 3)
      have h1 : 2 * n < 3 * 2 ^ (k + 1) := by omega
      rw [Nat.pow_succ] at h1
      omega
    obtain ⟨merged, hm_card, hm_mem, hm_all, hm_uniq, hreach⟩ :=
      phase1_reach n k hk1 hk_lo T hT (2 ^ (k - 1)) le_rfl
    set K2 := 2 ^ (k - 1) with hK2
    have hK2pos : 1 ≤ K2 := Nat.one_le_two_pow
    have hpk1 : 2 ^ (k + 1) = 4 * K2 := by rw [Nat.pow_succ, h2k]; ring
    have hpk2 : 2 ^ (k + 1 + 1) = 8 * K2 := by rw [Nat.pow_succ, hpk1]; ring
    set leaves := (Finset.Icc (3 * K2 + 1) n).val.map leaf with hleaves
    set F := merged + leaves with hFdef
    have hl_card : leaves.card = n - 3 * K2 := by simp [leaves]
    have hF_card : F.card = n - 2 * K2 := by
      rw [Multiset.card_add, hm_card, hl_card]
      omega
    obtain ⟨t_max, ht_mem, ht_p1⟩ :=
      hm_mem (2 ^ k) (by simp only [Finset.mem_Ico]; omega)
    have hleaf_mem : ∀ c ∈ leaves, ∃ i, c = leaf i ∧ 3 * K2 + 1 ≤ i ∧ i ≤ n := by
      intro c hc
      simp only [leaves, Multiset.mem_map, Finset.mem_val, Finset.mem_Icc] at hc
      obtain ⟨i, hi, rfl⟩ := hc
      exact ⟨i, rfl, hi.1, hi.2⟩
    have hbound : ∀ x ∈ F, 3 * K2 + 1 ≤ x.weight ∧ x.weight ≤ 3 * 2 ^ k := by
      intro x hx
      rcases Multiset.mem_add.mp hx with hxM | hxL
      · obtain ⟨j, hj, hjp⟩ := hm_all x hxM
        simp only [Finset.mem_Ico] at hj
        rw [hjp.1]
        omega
      · obtain ⟨i, rfl, hi1, hi2⟩ := hleaf_mem x hxL
        simp only [weight]
        omega
    have hne : NearEq F := by
      intro s hs t ht
      have h1 := hbound s hs
      have h2 := hbound t ht
      omega
    have hmw := merged_weights merged K2 hm_all hm_uniq
    have hmin_merged : ∀ t ∈ merged, t.minCodewordLength = 1 := by
      intro t ht
      obtain ⟨j, _, hj⟩ := hm_all t ht
      exact hj.2.2.2.1
    have htw : t_max.weight = 3 * (2 * K2) := by rw [ht_p1.1, h2k]
    have htmin : t_max.minCodewordLength = 1 := ht_p1.2.2.2.1
    have htlen : t_max.codewordLengths = Finset.Icc 1 (k + 1) := ht_p1.2.2.2.2 k rfl
    have htmax_cnt : (F.erase t_max).countP (fun t => t_max.weight ≤ t.weight) = 0 := by
      have hall := count_ge merged K2 (3 * (2 * K2)) hmw
      have hsplit : merged = t_max ::ₘ merged.erase t_max := (Multiset.cons_erase ht_mem).symm
      have hc1 : (merged.erase t_max).countP (fun t => 3 * (2 * K2) ≤ t.weight) = 0 := by
        have h := congrArg (Multiset.countP (fun t => 3 * (2 * K2) ≤ t.weight)) hsplit
        rw [Multiset.countP_cons] at h
        simp only [htw, le_refl, if_true] at h
        omega
      have hc2 : leaves.countP (fun t => 3 * (2 * K2) ≤ t.weight) = 0 := by
        rw [Multiset.countP_eq_zero]
        intro c hc hle
        obtain ⟨i, rfl, _, hi2⟩ := hleaf_mem c hc
        simp only [weight] at hle
        omega
      rw [hFdef, Multiset.erase_add_left_pos _ ht_mem, Multiset.countP_add, htw, hc1, hc2]
    have htF : t_max ∈ F := Multiset.mem_add.mpr (Or.inl ht_mem)
    have hleaf0 : ∀ c ∈ F, c.minCodewordLength = 0 → ∃ i, c = leaf i ∧ i ≤ n := by
      intro c hc h0
      rcases Multiset.mem_add.mp hc with hcM | hcL
      · have := hmin_merged c hcM; omega
      · obtain ⟨i, rfl, _, hi2⟩ := hleaf_mem c hcL
        exact ⟨i, rfl, hi2⟩
    have hgt_leaf : ∀ i, F.countP (fun t => i < t.weight) ≥
        2 * K2 + 1 - max (K2 + 1) (i / 3 + 1) := by
      intro i
      rw [hFdef, Multiset.countP_add]
      have := count_gt merged K2 i hmw
      omega
    have hm1 : 1 ≤ n - 2 * K2 := by omega
    have hcard_eq : F.card = n - 2 * K2 := hF_card
    -- the longest codeword (as in A126236)
    have hF_inv : Phase2Inv (k + 1) F := by
      refine ⟨by rw [hF_card]; omega, ⟨t_max, htF, ht_p1.2.2.1 k rfl, ?_⟩, ?_⟩
      · intro s hs
        have hlt : s.weight < t_max.weight := by
          have h0 := (Multiset.countP_eq_zero.mp htmax_cnt) s hs
          omega
        refine ⟨?_, hlt⟩
        rw [hFdef, Multiset.erase_add_left_pos _ ht_mem] at hs
        rcases Multiset.mem_add.mp hs with hsM | hsL
        · obtain ⟨j, hj, hjp⟩ := hm_all s (Multiset.mem_of_mem_erase hsM)
          simp only [Finset.mem_Ico] at hj
          have hj_lt : j < 2 ^ k := by
            rw [hjp.1, htw] at hlt
            rw [h2k]
            omega
          have hlog_lt : Nat.log 2 j < k :=
            (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hj_lt
          have := hjp.2.1
          omega
        · obtain ⟨i, rfl, _, _⟩ := hleaf_mem s hsL
          simp [maxCodewordLength]
      · intro s hs t ht
        have h1 := hbound s hs
        have h2 := hbound t ht
        omega
    have hmaxv := phase2_eval T (n - 2 * K2) (k + 1) F hcard_eq hF_inv hreach
    -- `t_max` ends at the shallowest level: lengths P+1, ..., P+k+1 all occur
    have htsub := phase2_sub T (n - 2 * K2) F t_max hcard_eq hm1 hne hreach htF
      (by rw [htmax_cnt]; exact Sl_pos _)
    have hrun : ∀ ℓ, Nat.log 2 (n - 2 * K2) + 1 ≤ ℓ → ℓ ≤ Nat.log 2 (n - 2 * K2) + k + 1 →
        ℓ ∈ T.codewordLengths := by
      intro ℓ h1 h2
      have hmem : ℓ - Nat.log 2 (n - 2 * K2) ∈ t_max.codewordLengths := by
        rw [htlen, Finset.mem_Icc]
        omega
      have := htsub _ hmem
      rwa [Nat.sub_add_cancel (by omega)] at this
    have hup := phase2_le T (n - 2 * K2) F t_max hcard_eq hm1 hne hreach htF
      (by rw [htmax_cnt]; exact Sl_pos _)
    rw [htmin] at hup
    have hcardT := fun h => card_of_nogaps T h
    rcases (show n < 4 * K2 ∨ (4 * K2 ≤ n ∧ n + 2 ≤ 6 * K2) ∨ n = 6 * K2 - 1 by omega)
      with hA | hB | hC
    · -- Case A: shortest = k, longest = 2k
      have hP : Nat.log 2 (n - 2 * K2) = k - 1 := by
        apply nat_log_eq
        · rw [← hK2]; omega
        · rw [Nat.sub_add_cancel hk1, h2k]; omega
      have hSl : Sl (n - 2 * K2) = 4 * K2 - n := by
        unfold Sl; rw [hP, Nat.sub_add_cancel hk1, h2k]; omega
      have hlow := phase2_gt T (n - 2 * K2) F 0 hcard_eq hm1 hne hreach (fun _ _ => Nat.zero_le _)
        (by
          intro c hc h0
          obtain ⟨i, rfl, hi⟩ := hleaf0 c hc h0
          have := hgt_leaf i
          show _ ≤ F.countP (fun t => i < t.weight)
          rw [hSl]
          omega)
      rw [hP] at hlow hup hmaxv hrun
      have hgap : ∀ ℓ, T.minCodewordLength ≤ ℓ → ℓ ≤ T.maxCodewordLength →
          ℓ ∈ T.codewordLengths := fun ℓ h1 h2 => hrun ℓ (by omega) (by omega)
      refine ⟨hgap, ?_⟩
      have hnot : ¬ ∃ j : ℕ, n + 1 = 3 * 2 ^ j := by
        rintro ⟨j, hj⟩
        rcases Nat.lt_or_ge j k with hjk | hjk
        · have : 2 ^ j ≤ K2 := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        · have : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hjk
          omega
      have hlogn : Nat.log 2 n = k := nat_log_eq (by omega) (by omega)
      rw [if_neg hnot, hlogn, hcardT hgap]
      omega
    · -- Case B: shortest = k (the leaf n), longest = 2k + 1
      have hP : Nat.log 2 (n - 2 * K2) = k := nat_log_eq (by omega) (by omega)
      have hSl : Sl (n - 2 * K2) = 6 * K2 - n := by
        unfold Sl; rw [hP, hpk1]; omega
      have hnL : leaf n ∈ leaves := by
        simp only [leaves, Multiset.mem_map, Finset.mem_val, Finset.mem_Icc]
        exact ⟨n, ⟨by omega, le_rfl⟩, rfl⟩
      have hnF : leaf n ∈ F := Multiset.mem_add.mpr (Or.inr hnL)
      have hnodup : leaves.Nodup :=
        Multiset.Nodup.map (fun a b h => by cases h; rfl) (Finset.nodup _)
      have hcnt : (F.erase (leaf n)).countP (fun t => n ≤ t.weight) =
          2 * K2 + 1 - max (K2 + 1) ((n + 2) / 3) := by
        rw [hFdef, Multiset.erase_add_right_pos _ hnL, Multiset.countP_add]
        have h0 : (leaves.erase (leaf n)).countP (fun t => n ≤ t.weight) = 0 := by
          rw [Multiset.countP_eq_zero]
          intro c hc hle
          have hc' := (Multiset.Nodup.mem_erase_iff hnodup).mp hc
          obtain ⟨i, rfl, _, hi2⟩ := hleaf_mem c hc'.2
          have hin : i ≠ n := fun h => hc'.1 (by rw [h])
          simp only [weight] at hle
          omega
        rw [h0, add_zero]
        exact count_ge merged K2 n hmw
      have hnsub := phase2_sub T (n - 2 * K2) F (leaf n) hcard_eq hm1 hne hreach hnF
        (by show (F.erase (leaf n)).countP (fun t => n ≤ t.weight) < _; rw [hcnt, hSl]; omega)
      have hPmem : Nat.log 2 (n - 2 * K2) ∈ T.codewordLengths := by
        simpa [codewordLengths] using hnsub 0 (by simp [codewordLengths])
      have hlow := phase2_ge T (n - 2 * K2) F 0 hcard_eq hm1 hne hreach
        (fun _ _ => Nat.zero_le _)
      rw [hP] at hlow hup hmaxv hrun hPmem
      have hgap : ∀ ℓ, T.minCodewordLength ≤ ℓ → ℓ ≤ T.maxCodewordLength →
          ℓ ∈ T.codewordLengths := by
        intro ℓ h1 h2
        rcases Nat.lt_or_ge ℓ (k + 1) with hl | hl
        · have : ℓ = k := by omega
          rw [this]; exact hPmem
        · exact hrun ℓ (by omega) (by omega)
      refine ⟨hgap, ?_⟩
      have hnot : ¬ ∃ j : ℕ, n + 1 = 3 * 2 ^ j := by
        rintro ⟨j, hj⟩
        rcases Nat.lt_or_ge j k with hjk | hjk
        · have : 2 ^ j ≤ K2 := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        · have : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hjk
          omega
      have hlogn : Nat.log 2 n = k + 1 := nat_log_eq (by rw [hpk1]; omega) (by rw [hpk2]; omega)
      have hlowm : k ≤ T.minCodewordLength := by omega
      have hminle : T.minCodewordLength ≤ k := (lengths_bounds T k hPmem).1
      rw [if_neg hnot, hlogn, hcardT hgap]
      omega
    · -- Case C: n = 3 * 2 ^ k - 1, shortest = k + 1, longest = 2k + 1
      have hP : Nat.log 2 (n - 2 * K2) = k := nat_log_eq (by omega) (by omega)
      have hSl : Sl (n - 2 * K2) = 1 := by
        unfold Sl; rw [hP, hpk1]; omega
      have hlow := phase2_gt T (n - 2 * K2) F 0 hcard_eq hm1 hne hreach (fun _ _ => Nat.zero_le _)
        (by
          intro c hc h0
          obtain ⟨i, rfl, hi⟩ := hleaf0 c hc h0
          have := hgt_leaf i
          show _ ≤ F.countP (fun t => i < t.weight)
          rw [hSl]
          omega)
      rw [hP] at hlow hup hmaxv hrun
      have hgap : ∀ ℓ, T.minCodewordLength ≤ ℓ → ℓ ≤ T.maxCodewordLength →
          ℓ ∈ T.codewordLengths := fun ℓ h1 h2 => hrun ℓ (by omega) (by omega)
      refine ⟨hgap, ?_⟩
      have hyes : ∃ j : ℕ, n + 1 = 3 * 2 ^ j := ⟨k, by rw [h2k]; omega⟩
      have hlogn : Nat.log 2 n = k + 1 := nat_log_eq (by rw [hpk1]; omega) (by rw [hpk2]; omega)
      rw [if_pos hyes, hlogn, hcardT hgap]
      omega

end OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a126237.main := by
  open OMA.S_oeis_a126237 OMA.S_oeis_a126237.CodeTree in
  classical
  intro n hn
  refine ⟨?_, ?_⟩
  · apply OMA.exists_huffman_of_pos n (initialForest n)
    · simp [initialForest]
    · omega
  · intro T hT
    exact OMA.main_facts n hn T hT
