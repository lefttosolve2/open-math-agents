import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1
import Mathlib
import Mathlib.Data.Finset.Powerset

/-! Reduce the 66 six-row layouts to 45 full extension searches and weight 16.
Fifteen pair-weight certificates and two exterior counts are unconditional.
Four of the remaining layouts force weight 16 by adding three rows.

Build the six-row layouts from the complete graph: delete missing pairs
and replace the edge sets of the nonsingleton columns by their vertex sets. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R3

namespace A1Closure

open Finset

private abbrev V := Fin 6
private abbrev S := Finset V
private abbrev F := Finset S
private def edges (s : S) : F := s.powersetCard 2
private def complete : F := edges univ
private def score (f : F) : Nat := ∑ t ∈ f, (t.card - 1)
private def move (e : Equiv.Perm V) (f : F) := f.map (mapEmbedding e.toEmbedding).toEmbedding
private def merge (f : F) (s : S) := insert s (f \ edges s)
private def block (n : Fin 64) : S := univ.filter fun a => n.val.testBit a.val
private def family (k : Nat) : F := (univ.filter fun n : Fin 64 => k.testBit n.val).image block

theorem score_move (e : Equiv.Perm V) (f : F) : score (move e f) = score f := by
  simp [score, move, mapEmbedding_apply]

theorem move_trans (e g : Equiv.Perm V) (f : F) :
    move g (move e f) = move (e.trans g) f := by
  unfold move
  rw [map_map]
  apply congrArg (fun k : S ↪ S => f.map k)
  ext s : 1
  change (s.map e.toEmbedding).map g.toEmbedding = s.map (e.trans g).toEmbedding
  exact map_map _ _ _

theorem move_erase (e : Equiv.Perm V) (f : F) (s : S) :
    move e (f.erase s) = (move e f).erase (s.map e.toEmbedding) := by
  rw [move, map_erase]
  rfl

theorem move_merge (e : Equiv.Perm V) (f : F) (s : S) :
    move e (merge f s) = merge (move e f) (s.map e.toEmbedding) := by
  simp only [move, merge, edges, map_insert, Finset.map_sdiff, powersetCard_map]
  rfl

theorem shared_score (C : Fin 19 → S)
    (rows : ∀ i : V, (univ.filter fun j => i ∈ C j).card = 5)
    (lin : ∀ p q, p ≠ q → (C p ∩ C q).card ≤ 1) :
    11 ≤ score ((univ.filter fun p => 2 ≤ (C p).card).image C) := by
  let shared := univ.filter fun p => 2 ≤ (C p).card
  have inj : (shared : Set (Fin 19)).InjOn C := by
    intro p hp q hq eq
    by_contra ne
    have small := lin p q ne
    rw [eq, inter_self] at small
    have := (mem_filter.mp hq).2
    omega
  have total : (∑ p, (C p).card) = 30 := by
    calc
      _ = ∑ p, ∑ i : V, if i ∈ C p then (1 : Nat) else 0 := by
        apply sum_congr rfl
        intro p _
        simp
      _ = ∑ i : V, ∑ p, if i ∈ C p then (1 : Nat) else 0 := sum_comm
      _ = ∑ _i : V, 5 := sum_congr rfl fun i _ => by simpa [← sum_filter] using rows i
      _ = _ := by decide
  have pointwise (p : Fin 19) : (C p).card ≤ 1 + (if 2 ≤ (C p).card then (C p).card-1 else 0) := by
    split <;> omega
  have bound := sum_le_sum (s := univ) fun p _ => pointwise p
  change 11 ≤ score (shared.image C)
  rw [score, sum_image inj]
  simp only [sum_add_distrib, ← sum_filter, total, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at bound
  dsimp only [shared]
  omega

private theorem edges_le (s : S) : edges s ⊆ complete :=
  powersetCard_mono (subset_univ s)

private theorem pair_score (f : F) (pairs : f ⊆ complete) : score f = f.card := by
  unfold score
  calc
    _ = ∑ _t ∈ f, 1 := sum_congr rfl fun t ht => by
      have hc := (mem_powersetCard.mp (pairs ht)).2
      omega
    _ = _ := by simp

private theorem score_le_pairs : ∀ s : S, s.card - 1 ≤ (edges s).card := by decide

/-- It suffices to certify the two local operations, only on the recorded orbits.
No assumption about the catalogue containing every layout enters the induction. -/
theorem generate (seen : F → Prop) (start : seen complete)
    (del : ∀ f s, seen f → s ∈ f → s.card = 2 → 11 ≤ score (f.erase s) → seen (f.erase s))
    (join : ∀ f s, seen f → 3 ≤ s.card → edges s ⊆ f → 11 ≤ score (merge f s) →
      seen (merge f s))
    (f : F) (large : ∀ s ∈ f, 2 ≤ s.card)
    (linear : ∀ s ∈ f, ∀ t ∈ f, s ≠ t → (s ∩ t).card ≤ 1)
    (enough : 11 ≤ score f) : seen f := by
  have covered (s : S) (hs : s ∈ f) (t : S) (ht : t ∈ f) (ne : s ≠ t) :
      Disjoint (edges s) (edges t) := by
    apply disjoint_left.mpr
    intro e h₁ h₂
    obtain ⟨es, ec⟩ := mem_powersetCard.mp h₁
    have small := linear s hs t ht ne
    have le := card_le_card (subset_inter es (mem_powersetCard.mp h₂).1)
    omega
  let all := f.biUnion edges
  have allPairs : all ⊆ complete := biUnion_subset.mpr fun t _ => edges_le t
  have cap : score f ≤ all.card := by
    change _ ≤ (f.biUnion edges).card
    rw [card_biUnion (fun s hs t ht ne => covered s hs t ht ne)]
    exact sum_le_sum fun t _ => score_le_pairs t
  let rec prune (x : F) (hx : x ⊆ complete) (ha : all ⊆ x) (known : seen x) : seen all := by
    by_cases eq : all = x
    · rwa [eq]
    obtain ⟨s, hs, out⟩ := exists_mem_notMem_of_card_lt_card
      (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ha, eq⟩))
    have sub : all ⊆ x.erase s := fun z hz =>
      mem_erase.mpr ⟨fun e => out (e ▸ hz), ha hz⟩
    have inc := card_le_card sub
    have cardS : s.card = 2 := (mem_powersetCard.mp (hx hs)).2
    have new := del x s known hs cardS (by
      rw [pair_score _ ((erase_subset _ _).trans hx)]
      omega)
    exact prune (x.erase s) ((erase_subset _ _).trans hx) sub new
  termination_by x.card
  decreasing_by exact card_lt_card (erase_ssubset hs)
  have base := prune complete Subset.rfl allPairs start
  -- For an unprocessed subfamily g, its cliques are still split into edges.
  let state (g : F) := (f \ g) ∪ g.biUnion edges
  have apart (g : F) (sub : g ⊆ f) : Disjoint (f \ g) (g.biUnion edges) := by
    apply disjoint_left.mpr
    intro t htg ht
    obtain ⟨s, hs, ht⟩ := mem_biUnion.mp ht
    obtain ⟨ts, c⟩ := mem_powersetCard.mp ht
    have lt := linear t (mem_sdiff.mp htg).1 s (sub hs) (fun eq => (mem_sdiff.mp htg).2 (eq ▸ hs))
    rw [inter_eq_left.mpr ts, c] at lt
    omega
  have state_score (g : F) (sub : g ⊆ f) : score f ≤ score (state g) := by
    change score f ≤ ∑ t ∈ (f \ g) ∪ g.biUnion edges, _
    rw [sum_union (apart g sub)]
    have part := sum_sdiff (f := fun t : S => t.card - 1) sub
    have pairs := pair_score (g.biUnion edges) (biUnion_subset.mpr fun t _ => edges_le t)
    have small : score g ≤ (g.biUnion edges).card := by
      rw [card_biUnion (fun s hs t ht ne => covered s (sub hs) t (sub ht) ne)]
      exact sum_le_sum fun t _ => score_le_pairs t
    change score (f \ g) + score g = score f at part
    change _ ≤ score (f \ g) + score (g.biUnion edges)
    omega
  let rec finish (g : F) (sub : g ⊆ f) (known : seen (state g)) : seen f := by
    by_cases empty : g = ∅
    · simpa [state, empty] using known
    obtain ⟨s, hs⟩ := nonempty_iff_ne_empty.mpr empty
    let rest := g.erase s
    have sub' : rest ⊆ f := (erase_subset _ _).trans sub
    have missing : s ∉ rest := notMem_erase _ _
    have step : insert s rest = g := insert_erase hs
    have no : Disjoint (edges s) (state rest \ {s}) := by
      apply disjoint_left.mpr
      intro t ht hz
      obtain ⟨hit, diff⟩ := mem_sdiff.mp hz
      rcases mem_union.mp hit with old | split
      · have ts := (mem_powersetCard.mp ht).1
        have eq := (mem_powersetCard.mp ht).2
        have bound := linear t (mem_sdiff.mp old).1 s (sub hs)
          (by simpa only [mem_singleton] using diff)
        rw [inter_eq_left.mpr ts, eq] at bound
        omega
      · obtain ⟨u, hu, he⟩ := mem_biUnion.mp split
        exact disjoint_left.mp (covered s (sub hs) u (sub' hu)
          (fun eq => missing (eq ▸ hu))) ht he
    have form : state g = (state rest \ {s}) ∪ edges s := by
      have rg : g.biUnion edges = edges s ∪ rest.biUnion edges := by
        rw [← step, biUnion_insert]
      ext z
      simp only [state, rg, mem_union, mem_sdiff, mem_singleton, rest, mem_erase]
      have notin : s ∉ (g.erase s).biUnion edges := by
        intro bad
        exact disjoint_left.mp (apart rest sub')
          (mem_sdiff.mpr ⟨sub hs, missing⟩) bad
      by_cases same : z = s
      · subst z
        simp [hs, notin]
      · simp [same, or_comm, or_left_comm]
    have old : s ∈ state rest := mem_union_left _ (mem_sdiff.mpr ⟨sub hs, missing⟩)
    have restore : insert s (state rest \ {s}) = state rest := by
      ext t
      simp only [mem_insert, mem_sdiff, mem_singleton]
      grind
    have sSize := large s (sub hs)
    have next : seen (state rest) := by
      by_cases two : s.card = 2
      · have edgeEq : edges s = {s} := by rw [edges, ← two, powersetCard_self]
        rw [form, edgeEq, union_singleton, restore] at known
        exact known
      · have mEq : merge (state g) s = state rest := by
          rw [merge, form, union_sdiff_cancel_right no.symm, restore]
        rw [← mEq]
        apply join _ _ known (by omega) (by rw [form]; exact subset_union_right)
        rw [mEq]
        exact enough.trans (state_score rest sub')
    exact finish rest sub' next
  termination_by g.card
  decreasing_by exact card_lt_card (erase_ssubset hs)
  apply finish f Subset.rfl
  simpa [state, all] using base

end A1Closure

/- Certify the closure table by checking each local operation and its relabeling. -/

namespace A1Closure

open Finset

private def labels : List Nat := [0x201161668, 0x601161668, 0x1601161668, 0x11601161668, 0x1011601161668, 0x600161668, 0x1600161668, 0x100001600161668, 0x10600161668, 0x1010600161668, 0x100000600161668, 0x10200161668, 0x1010200161668, 0x100000200161668, 0x1010000161668, 0x100000000161668, 0x1000600061668, 0x10000600061668, 0x1001200061668, 0x100001200061668, 0x10000200061668, 0x1011000061668] ++
  [0x100001000061668, 0x610060668, 0x1210060668, 0x11210060668, 0x1011210060668, 0x11010060668, 0x1011010060668, 0x1000000600060668, 0x1011200060668, 0x100001200060668, 0x1000000200060668, 0x100201120668, 0x4100201120668, 0x11401120668, 0x1011401120668, 0x100401120668, 0x1100401120668, 0x4100001120668, 0x4010200120668, 0x4100200120668, 0x100001400120668, 0x1100400120668] ++
  [0x4100000120668, 0x4000210020668, 0x1011010020668, 0x4011010020668, 0x4001010020668, 0x2011001100668, 0x2100001100668, 0x10040201020268, 0x10010404020268, 0x2041001040268, 0x2041010040268, 0x2040010040268, 0x11401144228, 0x2011401144228, 0x2001401144228, 0x2000401144228, 0x100001400144228, 0x2010400144228, 0x1011440020228, 0x2400001140228, 0x2041010040228, 0x1024004201008]

private abbrev Ix := Fin 66
private def rep (i : Ix) := labels[i.val]'(by exact i.isLt)
private def model (i : Ix) := family (rep i)
private def Seen (f : F) := ∃ i : Ix, ∃ e : Equiv.Perm V, f = move e (model i)

private def labelMask (s : S) : Fin 64 := ⟨(∑ a ∈ s, 2^a.val) % 64, Nat.mod_lt _ (by decide)⟩
private theorem unmask : ∀ s : S, block (labelMask s) = s := by decide +kernel

private def applyCode (w : Nat) (a : V) : V := ⟨((w >>> (3*a.val)) % 8) % 6, Nat.mod_lt _ (by decide)⟩
private def decodeMap (w : Nat) (f : F) : F := f.image fun s => s.image (applyCode w)

-- Each entry gives a target orbit (low seven bits) and the permutation
-- carrying its representative to the result of this operation.
private def entryCheck (records : List (Nat × Nat)) (n : Fin 64) (next : F) : Bool :=
  match records.lookup n.val with
  | none => false
  | some v =>
    let j : Ix := ⟨(v % 128) % 66, Nat.mod_lt _ (by decide)⟩
    let w := v / 128
    decide (∀ a b : V, applyCode w a = applyCode w b → a = b) &&
      decide (next = decodeMap w (model j))

theorem entry_sound {rs n next} (ok : entryCheck rs n next = true) : Seen next := by
  unfold entryCheck at ok
  split at ok
  · contradiction
  next v _ =>
    obtain ⟨inj, eq⟩ := Bool.and_eq_true_iff.mp ok
    have inj' : ∀ a b : V, applyCode (v / 128) a = applyCode (v / 128) b → a = b :=
      of_decide_eq_true inj
    let e := Equiv.ofBijective (applyCode (v / 128))
      (Finite.injective_iff_bijective.mp (fun {_ _} h => inj' _ _ h))
    refine ⟨⟨(v % 128) % 66, Nat.mod_lt _ (by decide)⟩, e, ?_⟩
    rw [of_decide_eq_true eq]
    unfold decodeMap move
    rw [map_eq_image]
    apply image_congr
    intro s _
    change _ = s.map e.toEmbedding
    rw [map_eq_image]
    rfl

private def localCheck (i : Ix) (rs : List (Nat × Nat)) (n : Fin 64) : Bool :=
  let f := model i
  let s := block n
  if s.card = 2 then
    if s ∈ f ∧ 11 ≤ score (f.erase s) then entryCheck rs n (f.erase s) else true
  else
    if 3 ≤ s.card ∧ edges s ⊆ f ∧ 11 ≤ score (merge f s) then
      entryCheck rs n (merge f s) else true

private def RowOK (i : Ix) (rs : List (Nat × Nat)) : Prop := ∀ n, localCheck i rs n = true
private def Local (i : Ix) : Prop := ∃ rs, RowOK i rs

private theorem seen_move (f : F) (h : Seen f) (e : Equiv.Perm V) : Seen (move e f) := by
  obtain ⟨i, g, rfl⟩ := h
  exact ⟨i, g.trans e, move_trans _ _ _⟩

theorem classified (cert : ∀ i, Local i) (C : Fin 19 → S)
    (rows : ∀ i : V, (univ.filter fun p => i ∈ C p).card = 5)
    (lin : ∀ p q, p ≠ q → (C p ∩ C q).card ≤ 1) :
    Seen ((univ.filter fun p => 2 ≤ (C p).card).image C) := by
  apply generate Seen
  · exact ⟨4, Equiv.refl _, (by decide +kernel : complete = model 4)⟩
  · rintro f s ⟨i,e,rfl⟩ hs hc enough
    obtain ⟨rs, checked⟩ := cert i
    obtain ⟨t, ht, rfl⟩ := mem_map.mp hs
    change (t.map e.toEmbedding).card = 2 at hc
    rw [card_map] at hc
    change 11 ≤ score ((move e _).erase (t.map e.toEmbedding)) at enough
    rw [← move_erase, score_move] at enough
    have h := checked (labelMask t)
    change localCheck i rs (labelMask t) = true at h
    simp only [localCheck, unmask, hc, ht, enough, and_self, if_true] at h
    change Seen ((move e _).erase (t.map e.toEmbedding))
    rw [← move_erase]
    exact seen_move _ (entry_sound h) e
  · rintro f s ⟨i,e,rfl⟩ hc all enough
    obtain ⟨rs, checked⟩ := cert i
    obtain ⟨t, rfl⟩ := e.finsetCongr.surjective s
    change 3 ≤ (t.map e.toEmbedding).card at hc
    rw [card_map] at hc
    change edges (t.map e.toEmbedding) ⊆ move e (model i) at all
    change (t.map e.toEmbedding).powersetCard 2 ⊆ (model i).map _ at all
    rw [powersetCard_map, map_subset_map] at all
    change edges t ⊆ model i at all
    change 11 ≤ score (merge (move e _) (t.map e.toEmbedding)) at enough
    rw [← move_merge, score_move] at enough
    have h := checked (labelMask t)
    change localCheck i rs (labelMask t) = true at h
    have ne : t.card ≠ 2 := by omega
    simp only [localCheck, unmask, ne, if_false, hc, all, enough, and_self, if_true] at h
    change Seen (merge (move e _) (t.map e.toEmbedding))
    rw [← move_merge]
    exact seen_move _ (entry_sound h) e
  · intro s hs
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
    exact (mem_filter.mp hp).2
  · intro s hs t ht ne
    obtain ⟨p, _, rfl⟩ := mem_image.mp hs
    obtain ⟨q, _, rfl⟩ := mem_image.mp ht
    exact lin p q (fun eq => ne (congrArg C eq))
  · exact shared_score C rows lin

end A1Closure

namespace A1Closure

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row0 : Local 0 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row1 : Local 1 := by
  refine ⟨[(3, 21531918), (5, 22056075), (6, 22121483), (7, 22090139), (9, 22579339), (10, 22644747), (11, 22614299), (12, 22709253), (13, 22679704), (14, 22687768), (17, 23095435), (18, 23160843), (19, 23137563), (20, 23225349), (21, 23202968), (22, 23211032), (24, 23282693), (25, 23267480), (26, 23275544), (28, 23282711), (33, 23281792), (34, 23282688), (35, 21531919)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row2 : Local 2 := by
  refine ⟨[(3, 21531916), (5, 22056076), (6, 22121484), (7, 22090140), (9, 15468680), (10, 15476744), (11, 22614297), (12, 15483912), (13, 22679705), (14, 22687769), (17, 19597448), (18, 19605512), (19, 23137561), (20, 19612680), (21, 23202969), (22, 23211033), (24, 23282694), (25, 18679953), (26, 18688017), (28, 18695185), (33, 23267457), (34, 23275521), (35, 21531917), (36, 23282689), (37, 22056077), (38, 22121485)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row3 : Local 3 := by
  refine ⟨[(3, 7081225), (5, 11275401), (6, 11283465), (7, 22090138), (9, 15468681), (10, 15476745), (11, 22614298), (12, 15483913), (13, 22679706), (14, 22687770), (15, 22684222), (17, 19425410), (18, 19490818), (19, 17345802), (20, 19555330), (21, 17869962), (22, 17935370), (23, 17896864), (24, 19612674), (25, 18393226), (26, 18458634), (27, 18421024), (28, 18523146), (29, 18486432), (30, 18494496), (33, 23095426), (34, 23160834), (35, 21531914), (36, 23225346), (37, 22056074), (38, 22121482), (39, 22090144), (40, 23282690), (41, 22579338), (42, 22644746), (43, 22614304), (44, 22709258), (45, 22679712), (46, 22687776)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row4 : Local 4 := by
  refine ⟨[(3, 4558083), (5, 8752259), (6, 9276419), (7, 8958343), (9, 12945539), (10, 13469699), (11, 13152519), (12, 13992963), (13, 13676679), (14, 13742087), (15, 13702685), (17, 17131651), (18, 17655811), (19, 17345799), (20, 18179075), (21, 17869959), (22, 17935367), (23, 17896861), (24, 18695171), (25, 18393223), (26, 18458631), (27, 18421021), (28, 18523143), (29, 18486429), (30, 18494493), (33, 21260419), (34, 21784579), (35, 21531911), (36, 22307843), (37, 22056071), (38, 22121479), (39, 22090141), (40, 22823939), (41, 22579335), (42, 22644743), (43, 22614301), (44, 22709255), (45, 22679709), (46, 22687773), (48, 23282691), (49, 23095431), (50, 23160839), (51, 23137565), (52, 23225351), (53, 23202973), (54, 23211037), (56, 23282695), (57, 23267485), (58, 23275549), (60, 23282717)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row5 : Local 5 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row6 : Local 6 := by
  refine ⟨[(3, 7102750), (5, 11296926), (6, 11297822), (7, 23208376), (9, 15468677), (10, 15476741), (11, 15274273), (12, 15483909), (13, 15339681), (14, 15347745), (17, 19597445), (18, 19605509), (19, 19467553), (20, 19612677), (21, 19532961), (22, 19541025), (33, 23267461), (34, 23275525), (35, 23137569), (36, 23282693), (37, 23202977), (38, 23211041)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row7 : Local 7 := by
  refine ⟨[(3, 7102746), (5, 11296922), (6, 11297818), (7, 9276473), (9, 15468682), (10, 15476746), (11, 13467938), (12, 15483914), (13, 13992098), (14, 13992994), (15, 15344191), (17, 19597450), (18, 19605514), (19, 17654050), (20, 19612682), (21, 18178210), (22, 18179106), (23, 19538367), (33, 23267466), (34, 23275530), (35, 21782818), (36, 23282698), (37, 22306978), (38, 22307874), (39, 23208383)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row8 : Local 8 := by
  refine ⟨[(3, 23137571), (5, 10838162), (6, 10839058), (7, 17896878), (9, 15483026), (10, 15483922), (11, 22614318), (12, 22823952), (13, 13992104), (14, 13993000), (17, 19554443), (18, 19555339), (19, 19466661), (20, 19555333), (21, 18156692), (22, 18164756), (33, 23281803), (34, 23282699), (35, 23137573), (40, 23282693), (41, 22808724), (42, 22816788)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row9 : Local 9 := by
  refine ⟨[(3, 7104548), (5, 10723468), (6, 10724364), (7, 10555046), (9, 15368332), (10, 15369228), (11, 15272486), (12, 13992968), (13, 13676691), (14, 13742099), (17, 19554444), (18, 19555340), (19, 19466662), (20, 18179080), (21, 17869971), (22, 17935379), (33, 23281804), (34, 23282700), (35, 23137574), (40, 22823944), (41, 22579347), (42, 22644755), (48, 23282696), (49, 23095443), (50, 23160851)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row10 : Local 10 := by
  refine ⟨[(3, 21782822), (5, 11296921), (6, 11297817), (7, 9276474), (9, 15483027), (10, 15483923), (11, 22614319), (12, 22709265), (13, 13992105), (14, 13993001), (17, 19611795), (18, 19612691), (19, 23137583), (20, 23225361), (21, 18178217), (22, 18179113), (33, 23281805), (34, 23282701), (35, 21782823)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row11 : Local 11 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row12 : Local 12 := by
  refine ⟨[(3, 7104547), (5, 11297827), (6, 19541022), (7, 9204785), (9, 15347733), (10, 22644754), (11, 15272491), (12, 22709266), (13, 15337003), (14, 13742111), (17, 19541013), (18, 23160850), (19, 19466667), (20, 23225362), (21, 19531179), (22, 17935391), (33, 23282702), (40, 22823947), (41, 22579350), (48, 23282699), (49, 23095446)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row13 : Local 13 := by
  refine ⟨[(3, 21782821), (5, 22306981), (6, 22307873), (7, 23208379), (9, 22808726), (10, 22644756), (11, 22614320), (12, 22709268), (13, 22679728), (14, 22687789), (17, 23267478), (18, 23160852), (19, 23137584), (20, 23225364), (21, 23202992), (22, 23211053), (33, 23282703)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row14 : Local 14 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row15 : Local 15 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row16 : Local 16 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row17 : Local 17 := by
  refine ⟨[(3, 23137585), (5, 11296927), (6, 11297823), (7, 23208380), (9, 15483032), (10, 15483928), (11, 13469755), (12, 15483927), (13, 13992109), (14, 13993005), (17, 19611796), (18, 19612692), (19, 19467570), (33, 23281812), (34, 23282708), (35, 23137586)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row18 : Local 18 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row19 : Local 19 := by
  refine ⟨[(3, 17654059), (5, 22306987), (6, 23211048), (7, 9276477), (9, 15483946), (10, 19605535), (11, 18456884), (12, 23282719), (13, 22708404), (14, 15369267), (17, 19605526), (18, 19490836), (19, 17654060), (33, 23282710), (36, 23225364), (37, 22306988)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row20 : Local 20 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row21 : Local 21 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row22 : Local 22 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row23 : Local 23 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row24 : Local 24 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row25 : Local 25 := by
  refine ⟨[(3, 6509614), (5, 11297835), (6, 10824744), (7, 9219125), (9, 15483947), (10, 15018024), (11, 13412405), (17, 19612709), (18, 19612705), (19, 17519666), (33, 23282715), (36, 23225368), (37, 22306992), (40, 23282712), (41, 22823088)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row26 : Local 26 := by
  refine ⟨[(3, 6509596), (5, 11297830), (6, 5534745), (7, 5530287), (9, 15483942), (10, 6050841), (11, 6046383), (17, 19612710), (18, 6509593), (19, 6505135), (33, 23282716), (36, 22307865), (37, 22306991), (40, 22823961), (41, 22823087), (48, 23282713), (49, 23281839)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row27 : Local 27 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row28 : Local 28 := by
  refine ⟨[(3, 21784632), (5, 22306990), (6, 22307886), (7, 4361916), (9, 22823086), (10, 22823982), (11, 4426428), (17, 23281838), (18, 23282734), (19, 4483772), (36, 22307867), (40, 22823963), (48, 23282715)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row29 : Local 29 := by
  refine ⟨[(3, 7104574), (5, 11296928), (6, 11297824), (7, 9276479), (9, 15483040), (10, 15483936), (11, 13469759), (17, 19611808), (18, 19612704), (19, 17655871), (33, 23281824), (34, 23282720), (35, 21784639)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row30 : Local 30 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row31 : Local 31 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row32 : Local 32 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row33 : Local 33 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row34 : Local 34 := by
  refine ⟨[(3, 7032879), (5, 11283503), (6, 22121513), (7, 9276470), (9, 15476783), (10, 22644777), (11, 13469750), (17, 19612719), (20, 23225385), (21, 18179126), (24, 23282729), (25, 18695222), (33, 23282727)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row35 : Local 35 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row36 : Local 36 := by
  refine ⟨[(3, 4412963), (5, 8664483), (6, 9245091), (7, 8958378), (9, 12858659), (10, 13439267), (11, 13152554), (17, 16995491), (20, 18156707), (21, 17869994), (24, 18679971), (25, 18393258), (34, 21712931), (36, 22293539), (38, 22121514), (40, 22816803), (42, 22644778), (48, 23282723), (52, 23225386), (56, 23282730)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row37 : Local 37 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row38 : Local 38 := by
  refine ⟨[(3, 7029294), (5, 22290865), (6, 21655595), (7, 5574196), (9, 22815025), (10, 21712939), (11, 6097460), (17, 19611822), (20, 23225387), (21, 18156724), (24, 23282731), (25, 18679988), (34, 21712933), (48, 23282725)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row39 : Local 39 := by
  refine ⟨[(3, 21709362), (5, 22290866), (6, 22121516), (7, 22090167), (9, 22815026), (10, 22644780), (11, 22614327), (17, 23281842), (20, 23225388), (21, 23202999), (24, 23282732), (25, 23267511)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row40 : Local 40 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row41 : Local 41 := by
  refine ⟨[(3, 7047220), (5, 11297844), (6, 22307891), (7, 9276480), (9, 15476784), (10, 15476781), (11, 13469751), (17, 19612720), (20, 19612717), (21, 18179127), (33, 23282732)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row42 : Local 42 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row43 : Local 43 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row44 : Local 44 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row45 : Local 45 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row46 : Local 46 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row47 : Local 47 := by
  refine ⟨[(3, 21784636), (5, 19532981), (6, 23211060), (7, 10592704), (9, 19597493), (10, 23275572), (11, 14786880), (17, 19611826), (36, 23225392), (40, 23282736)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row48 : Local 48 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row49 : Local 49 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row50 : Local 50 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row51 : Local 51 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row52 : Local 52 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row53 : Local 53 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row54 : Local 54 := by
  refine ⟨[(3, 18686272), (5, 22823104), (6, 23282752), (7, 22293569), (9, 15468727), (18, 19605559), (36, 23282743)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row55 : Local 55 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row56 : Local 56 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row57 : Local 57 := by
  refine ⟨[(3, 5812538), (5, 10006714), (9, 13676730), (18, 19490874), (20, 19555386), (24, 19612730), (34, 23160890), (36, 23225402), (40, 23282746)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row58 : Local 58 := by
  refine ⟨[(3, 6099261), (5, 10293437), (9, 13963451), (18, 19605565), (20, 19612733), (24, 13992123), (34, 23275579), (36, 23282747)], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row59 : Local 59 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row60 : Local 60 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row61 : Local 61 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row62 : Local 62 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row63 : Local 63 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row64 : Local 64 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem row65 : Local 65 := by
  refine ⟨[], ?_⟩
  unfold RowOK
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem checked : ∀ i : Ix, Local i := by
  intro i
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
  · exact row61
  · exact row62
  · exact row63
  · exact row64
  · exact row65

end A1Closure



/- Pair weights obstruct a covering by 37 triples, independently of the exterior points. -/

namespace A2Bounds

open Finset

private abbrev Pt := Fin 19
private abbrev Sig := Finset (Fin 6)
private def shared (C : Pt → Sig) := (univ.filter fun p => 2 ≤ (C p).card).image C
private def fiber (C : Pt → Sig) (s : Sig) := (univ.filter fun p => C p = s).card
private def block (n : Fin 64) : Sig := univ.filter fun i => n.val.testBit i.val
private def family (k : Nat) := (univ.filter fun n : Fin 64 => k.testBit n.val).image block

private def Compatible (C : Pt → Sig) : Prop :=
  ∃ B : Fin 37 → Finset Pt, (∀ b, (B b).card = 3) ∧
    ∀ p q, p ≠ q → Disjoint (C p) (C q) → ∃ b, p ∈ B b ∧ q ∈ B b

-- The following two counting arguments adapt the six-layout obstruction in
-- the project's R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H1 proof.
theorem relabel (C D : Pt → Sig)
    (sharedCounts : ∀ s, 2 ≤ s.card → fiber C s = fiber D s)
    (rows : ∀ i, (univ.filter fun p => i ∈ C p).card = (univ.filter fun p => i ∈ D p).card) :
    ∃ e : Equiv.Perm Pt, ∀ p, C (e p) = D p := by
  classical
  have singles (i : Fin 6) : fiber C {i} = fiber D {i} := by
    let U : Finset Sig := univ.filter fun s => i ∈ s
    have hi : {i} ∈ U := by simp [U]
    have count (M : Pt → Sig) : ∑ s ∈ U, fiber M s = (univ.filter fun p => i ∈ M p).card := by
      simpa [U, fiber] using sum_card_fiberwise_eq_card_filter (univ : Finset Pt) U M
    have eq := (count C).trans ((rows i).trans (count D).symm)
    rw [← add_sum_erase _ _ hi, ← add_sum_erase U (fiber D) hi] at eq
    have rest : ∑ s ∈ U.erase {i}, fiber C s = ∑ s ∈ U.erase {i}, fiber D s := by
      apply sum_congr rfl
      intro s hs
      obtain ⟨ne, present⟩ := mem_erase.mp hs
      apply sharedCounts
      by_contra! small
      exact ne ((eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mp present).2)
        (by simp; omega)).symm)
    omega
  have nonempty (s : Sig) (hs : s.Nonempty) : fiber C s = fiber D s := by
    by_cases large : 2 ≤ s.card
    · exact sharedCounts s large
    obtain ⟨i, rfl⟩ := card_eq_one.mp (by have := card_pos.mpr hs; omega : s.card = 1)
    exact singles i
  have empty : fiber C ∅ = fiber D ∅ := by
    have total (M : Pt → Sig) : ∑ s, fiber M s = 19 := by
      simpa [fiber] using sum_card_fiberwise_eq_card_filter (univ : Finset Pt) (univ : Finset Sig) M
    have eq := (total C).trans (total D).symm
    rw [← add_sum_erase _ _ (mem_univ (∅ : Sig)), ← add_sum_erase _ (fiber D) (mem_univ (∅ : Sig))] at eq
    have rest : ∑ s ∈ univ.erase (∅ : Sig), fiber C s = ∑ s ∈ univ.erase (∅ : Sig), fiber D s :=
      sum_congr rfl fun s hs => nonempty s (nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1)
    omega
  have e (s : Sig) : {p // D p = s} ≃ {p // C p = s} := Fintype.equivOfCardEq (by
    have eq : fiber D s = fiber C s := by
      rcases s.eq_empty_or_nonempty with rfl | h
      · exact empty.symm
      · exact (nonempty _ h).symm
    simpa [fiber, Fintype.card_subtype] using eq)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

private theorem hist (C : Pt → Sig) (lin : ∀ p q, p ≠ q → (C p ∩ C q).card ≤ 1)
    (s : Sig) (large : 2 ≤ s.card) : fiber C s = if s ∈ shared C then 1 else 0 := by
  have bound : fiber C s ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    by_contra ne
    have le := lin p q ne
    rw [(mem_filter.mp hp).2, (mem_filter.mp hq).2, inter_self] at le
    omega
  by_cases mem : s ∈ shared C
  · obtain ⟨p, _, eq⟩ := mem_image.mp mem
    have pos : 0 < fiber C s := card_pos.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, eq⟩⟩
    rw [if_pos mem]
    omega
  · rw [if_neg mem]
    by_contra nonzero
    obtain ⟨p, hp⟩ := card_pos.mp (Nat.pos_of_ne_zero nonzero)
    obtain eq := (mem_filter.mp hp).2
    exact mem (mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, eq ▸ large⟩, eq⟩)

theorem weighted (w : Pt → Pt → Nat) (cap : Nat)
    (total : 37 * (2*cap) < ∑ x, ∑ y, w x y) (diag : ∀ x, w x x = 0)
    (sym : ∀ x y, w x y = w y x)
    (triangle : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → w x y + w x z + w y z ≤ cap)
    (B : Fin 37 → Finset Pt) (size : ∀ b, (B b).card = 3)
    (cover : ∀ x y, 0 < w x y → ∃ b, x ∈ B b ∧ y ∈ B b) : False := by
  let part (b : Fin 37) (x y : Pt) := if x ∈ B b then if y ∈ B b then w x y else 0 else 0
  have one (b : Fin 37) : ∑ x, ∑ y, part b x y ≤ 2*cap := by
    obtain ⟨x,y,z,hxy,hxz,hyz,h⟩ := card_eq_three.mp (size b)
    have sumEq : ∑ x, ∑ y, part b x y = ∑ x ∈ B b, ∑ y ∈ B b, w x y := by
      simp [part, sum_ite_mem, sum_ite_irrel]
    rw [sumEq, h]
    have hx : x ∉ ({y,z} : Finset Pt) := by simp [hxy,hxz]
    have hy : y ∉ ({z} : Finset Pt) := by simp [hyz]
    simp only [sum_insert hx, sum_insert hy, sum_singleton, diag]
    have ht := triangle x y z hxy hxz hyz
    rw [sym y x, sym z x, sym z y]
    omega
  have le (x y : Pt) : w x y ≤ ∑ b, part b x y := by
    by_cases pos : 0 < w x y
    · obtain ⟨b,hx,hy⟩ := cover x y pos
      simpa [part, hx, hy] using single_le_sum (f := fun b => part b x y)
        (fun _ _ => Nat.zero_le _) (mem_univ b)
    · omega
  have bound : ∑ x, ∑ y, w x y ≤ 37*(2*cap) := calc
    _ ≤ ∑ x, ∑ y, ∑ b, part b x y := sum_le_sum fun x _ => sum_le_sum fun y _ => le x y
    _ = ∑ b, ∑ x, ∑ y, part b x y := by
      simp_rw [sum_comm (f := fun y b => part b _ y)]
      rw [sum_comm]
    _ ≤ _ := by simpa using sum_le_sum (s := (univ : Finset (Fin 37))) fun b _ => one b
  omega

private structure Witness where
  key : Nat
  columns : Array Nat
  weights : Array Nat
  cap : Nat

private def column (w : Witness) (p : Pt) : Sig := univ.filter fun i => w.columns[p.val]!.testBit i.val
private def wt (w : Witness) (x y : Pt) : Nat := (w.weights[x.val]! >>> (3*y.val)) % 8

private def Check (w : Witness) : Prop :=
  shared (column w) = family w.key ∧
  (∀ p q : Pt, p ≠ q → ((column w p) ∩ column w q).card ≤ 1) ∧
  (∀ i : Fin 6, (univ.filter fun p => i ∈ column w p).card = 5) ∧
  37 * (2*w.cap) < ∑ x, ∑ y, wt w x y ∧
  (∀ x, wt w x x = 0) ∧ (∀ x y, wt w x y = wt w y x) ∧
  (∀ x y, 0 < wt w x y → Disjoint (column w x) (column w y)) ∧
  ∀ x y z, x ≠ y → x ≠ z → y ≠ z → wt w x y + wt w x z + wt w y z ≤ w.cap

theorem align (C G : Pt → Sig)
    (rows : ∀ i, (univ.filter fun p => i ∈ C p).card = 5)
    (lin : ∀ p q, p ≠ q → (C p ∩ C q).card ≤ 1)
    (row5 : ∀ i, (univ.filter fun p => i ∈ G p).card = 5)
    (cd : ∀ p q, p ≠ q → (G p ∩ G q).card ≤ 1)
    (e : Equiv.Perm (Fin 6)) (eq : shared C = (shared G).image (fun s => s.image e)) :
    ∃ g : Equiv.Perm Pt, ∀ p, (C (g p)).map e.symm.toEmbedding = G p := by
  let D (p : Pt) := (C p).map e.symm.toEmbedding
  have drow (a : Fin 6) : (univ.filter fun p => a ∈ D p).card = 5 := by
    simpa [D, mem_map_equiv] using rows (e a)
  have dlin p q (ne : p ≠ q) : (D p ∩ D q).card ≤ 1 := by
    simpa only [D, ← Finset.map_inter, card_map] using lin p q ne
  have familyD : shared D = shared G := by
    have moveEq : shared D = (shared C).image (fun s => s.map e.symm.toEmbedding) := by
      simp [shared, D, image_image, Function.comp_def]
    rw [moveEq, eq, image_image]
    calc
      _ = (shared G).image id := by
        apply image_congr
        intro s _
        change (s.image e).map e.symm.toEmbedding = s
        simp [map_eq_image, image_image]
      _ = _ := image_id
  exact relabel D G
    (fun s hs => by rw [hist D dlin _ hs, hist _ cd _ hs, familyD])
    (fun a => (drow a).trans (row5 a).symm)

theorem reject (w : Witness) (check : Check w) (C : Pt → Sig)
    (rows : ∀ i, (univ.filter fun p => i ∈ C p).card = 5)
    (lin : ∀ p q, p ≠ q → (C p ∩ C q).card ≤ 1) (cover : Compatible C)
    (e : Equiv.Perm (Fin 6)) (eq : shared C = (family w.key).image (fun s => s.image e)) : False := by
  obtain ⟨fam, cd, row5, tot, diag, sym, sep, tri⟩ := check
  obtain ⟨g, hg⟩ := align C (column w) rows lin row5 cd e (fam.symm ▸ eq)
  obtain ⟨B, size, covered⟩ := cover
  apply weighted (wt w) w.cap tot diag sym tri (fun b => (B b).map g.symm.toEmbedding)
    (fun b => by simp [size])
  intro x y pos
  have ne : g x ≠ g y := fun h => by simp [g.injective h, diag] at pos
  have dis : Disjoint (C (g x)) (C (g y)) := by
    have h := sep x y pos
    rw [← hg x, ← hg y] at h
    exact (Finset.disjoint_map _).mp h
  obtain ⟨b, bx, by'⟩ := covered _ _ ne dis
  exact ⟨b, by simpa [mem_map_equiv] using bx, by simpa [mem_map_equiv] using by'⟩

end A2Bounds


/- Extract a cover of the marked pairs from a hypothetical plane. -/

namespace A2Bounds

open Finset

private abbrev Inc := Fin 111 → Fin 111 → Bool
private def plane (A : Inc) : Prop :=
  (∀ l, (univ.filter fun p => A l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => A l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, A l p = true ∧ A m p = true) ∧
  (∀ p q, p ≠ q → ∃! l, A l p = true ∧ A l q = true)

private def trace (A : Inc) (s : Finset (Fin 111)) (l : Fin 111) :=
  (s.filter fun p => A l p = true).card
private def lines (A : Inc) (s : Finset (Fin 111)) (n : Nat) := univ.filter fun l => trace A s l = n
private def profile (A : Inc) (s : Finset (Fin 111)) : Prop :=
  s.card = 19 ∧ (∀ l, trace A s l = 1 ∨ trace A s l = 3 ∨ trace A s l = 5) ∧
  ((lines A s 1).card = 68 ∧ (lines A s 3).card = 37 ∧ (lines A s 5).card = 6) ∧
  ∀ p, (univ.filter fun l => trace A s l = 3 ∧ A l p = true).card +
    2 * (univ.filter fun l => trace A s l = 5 ∧ A l p = true).card = if p ∈ s then 9 else 4

-- This formulation retains all incidences, not merely the triangle covering.
private def Extends (k : Nat) : Prop :=
  ∃ (A : Inc) (s : Finset (Fin 111)), plane A ∧ profile A s ∧
    ∃ (h : Fin 6 ≃ ↥(lines A s 5)) (v : Pt ≃ ↥s) (e : Equiv.Perm (Fin 6)),
      shared (fun j => univ.filter fun i => A (h i).val (v j).val = true) =
        (family k).image (fun t => t.image e)

theorem trace_eq (A : Inc) (s : Finset (Fin 111)) (v : Pt ≃ ↥s) (l : Fin 111) :
    (univ.filter fun p => A l (v p).val = true).card = trace A s l := by
  apply card_bij (fun p _ => (v p).val)
  · intro p hp
    exact mem_filter.mpr ⟨(v p).property, (mem_filter.mp hp).2⟩
  · intro p _ q _ h
    exact v.injective (Subtype.ext h)
  · intro q hq
    obtain ⟨inside, on⟩ := mem_filter.mp hq
    let p := v.symm ⟨q, inside⟩
    have eq : (v p).val = q := congrArg Subtype.val (v.apply_symm_apply ⟨q, inside⟩)
    exact ⟨p, mem_filter.mpr ⟨mem_univ _, eq ▸ on⟩, eq⟩

theorem extract (A : Inc) (s : Finset (Fin 111)) (pl : plane A) (prof : profile A s)
    (h : Fin 6 ≃ ↥(lines A s 5)) (v : Pt ≃ ↥s) :
    let C (p : Pt) := univ.filter fun i => A (h i).val (v p).val = true
    (∀ i, (univ.filter fun p => i ∈ C p).card = 5) ∧
    (∀ p q, p ≠ q → (C p ∩ C q).card ≤ 1) ∧ Compatible C := by
  intro C
  have pv : Function.Injective (fun p => (v p).val) := Subtype.val_injective.comp v.injective
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simpa [C] using (trace_eq A s v (h i).val).trans (mem_filter.mp (h i).property).2
  · intro p q ne
    apply card_le_one.mpr
    intro i hi j hj
    apply h.injective
    apply Subtype.ext
    apply (pl.2.2.2 _ _ (pv.ne ne)).unique
    · exact ⟨(mem_filter.mp (mem_inter.mp hi).1).2, (mem_filter.mp (mem_inter.mp hi).2).2⟩
    · exact ⟨(mem_filter.mp (mem_inter.mp hj).1).2, (mem_filter.mp (mem_inter.mp hj).2).2⟩
  · have num : Fintype.card (lines A s 3) = 37 := by simpa using prof.2.2.1.2.1
    let b : Fin 37 ≃ ↥(lines A s 3) := (Fintype.equivFinOfCardEq num).symm
    refine ⟨fun j => univ.filter fun p => A (b j).val (v p).val = true, ?_, ?_⟩
    · exact fun j => (trace_eq A s v _).trans (mem_filter.mp (b j).property).2
    · intro p q ne dis
      obtain ⟨l, hl, _⟩ := pl.2.2.2 _ _ (pv.ne ne)
      rcases prof.2.1 l with one | three | five
      · have := (card_le_one.mp one.le _ (mem_filter.mpr ⟨(v p).property, hl.1⟩) _
          (mem_filter.mpr ⟨(v q).property, hl.2⟩))
        exact (ne (pv this)).elim
      · let l' : ↥(lines A s 3) := ⟨l, mem_filter.mpr ⟨mem_univ _, three⟩⟩
        exact ⟨b.symm l', mem_filter.mpr ⟨mem_univ _, by simpa [l'] using hl.1⟩,
          mem_filter.mpr ⟨mem_univ _, by simpa [l'] using hl.2⟩⟩
      · let l' : ↥(lines A s 5) := ⟨l, mem_filter.mpr ⟨mem_univ _, five⟩⟩
        have ip : h.symm l' ∈ C p := mem_filter.mpr ⟨mem_univ _, by simpa [l'] using hl.1⟩
        have iq : h.symm l' ∈ C q := mem_filter.mpr ⟨mem_univ _, by simpa [l'] using hl.2⟩
        exact (disjoint_left.mp dis ip iq).elim

theorem reject_extension (w : Witness) (ok : Check w) : ¬ Extends w.key := by
  rintro ⟨A, s, pl, prof, h, v, e, eq⟩
  obtain ⟨rows, lin, cover⟩ := extract A s pl prof h v
  exact reject w ok _ rows lin cover e eq

end A2Bounds


/- Three exterior crossings with pairwise common heavy lines cannot all be
joined to an empty marked column by just two non-medium lines. -/

namespace A2Bounds

open Finset

theorem exterior_pigeonhole {L P : Type} [Fintype L] [DecidableEq L]
    (A : L → P → Bool) (h : Fin 6 ↪ L) (inside : Set P) (base : P) (hb : base ∈ inside)
    (meet : ∀ l m, l ≠ m → ∃! p, A l p = true ∧ A m p = true)
    (join : ∀ p q, p ≠ q → ∃! l, A l p = true ∧ A l q = true)
    (off : ∀ a, A (h a) base ≠ true) (rest : Finset L) (few : rest.card ≤ 2)
    (bound : ∀ q ∉ inside,
      let atQ := univ.filter fun a => A (h a) q = true
      2 ≤ atQ.card → atQ.card ≤ 2 ∧ ∀ l, A l base = true → A l q = true → l ∈ rest)
    (D : Fin 3 → Sig) (two : ∀ i, (D i).card = 2) (diff : Function.Injective D)
    (common : ∀ i j, i ≠ j → (D i ∩ D j).Nonempty)
    (miss : ∀ i p, p ∈ inside → ¬ D i ⊆ univ.filter fun a => A (h a) p = true) : False := by
  let atQ (q : P) := univ.filter fun a => A (h a) q = true
  have cross (i : Fin 3) : ∃ q, q ∉ inside ∧ atQ q = D i ∧
      ∀ l, A l base = true → A l q = true → l ∈ rest := by
    obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp (two i)
    obtain ⟨q, ⟨aq,bq⟩, _⟩ := meet (h a) (h b) (h.injective.ne ne)
    have sub : D i ⊆ atQ q := by
      rw [eq]
      intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact mem_filter.mpr ⟨mem_univ _, aq⟩
      · rw [mem_singleton.mp ht]
        exact mem_filter.mpr ⟨mem_univ _, bq⟩
    have out : q ∉ inside := fun hq => miss i q hq sub
    obtain ⟨size, line⟩ := bound q out ((two i) ▸ card_le_card sub)
    exact ⟨q, out, (eq_of_subset_of_card_le sub ((two i).symm ▸ size)).symm, line⟩
  choose q out here line using cross
  have qi : Function.Injective q := fun i j eq =>
    diff ((here i).symm.trans ((congrArg atQ eq).trans (here j)))
  have joins (i : Fin 3) := join base (q i) (fun eq => out i (eq ▸ hb))
  let l (i : Fin 3) := (joins i).choose
  have on (i : Fin 3) : A (l i) base = true ∧ A (l i) (q i) = true := (joins i).choose_spec.1
  have inj : Function.Injective l := by
    intro i j eq
    by_contra ne
    obtain ⟨a, ha⟩ := common i j ne
    obtain ⟨ai, aj⟩ := mem_inter.mp ha
    rw [← here i] at ai
    rw [← here j] at aj
    have same : l i = h a := (join (q i) (q j) (qi.ne ne)).unique
      ⟨(on i).2, eq ▸ (on j).2⟩ ⟨(mem_filter.mp ai).2, (mem_filter.mp aj).2⟩
    exact off a (same ▸ (on i).1)
  have impossible : (univ : Finset (Fin 3)).card ≤ rest.card :=
    card_le_card_of_injOn l (fun i _ => line i _ (on i).1 (on i).2) inj.injOn
  simp only [card_univ, Fintype.card_fin] at impossible
  omega

private def extKey : Fin 2 → Nat := ![0x601161668, 0x1600161668]
private def extColumns (t : Fin 2) (p : Pt) : Sig :=
  let cs : Fin 2 → Array Nat := ![#[3,5,6,9,10,12,17,18,20,24,33,34,4,8,16,32,32,32,0],
    #[3,5,6,9,10,12,17,18,20,33,34,36,8,8,16,16,32,32,0]]
  univ.filter fun i => (cs t)[p.val]!.testBit i.val
private def missing (t : Fin 2) (j : Fin 3) : Sig :=
  let pairs : Fin 2 → Fin 3 → Fin 64 := ![![36,40,48], ![24,40,48]]
  block (pairs t j)

private theorem ext_data (t : Fin 2) :
    shared (extColumns t) = family (extKey t) ∧
    (∀ i : Fin 6, (univ.filter fun p => i ∈ extColumns t p).card = 5) ∧
    (∀ p q : Pt, p ≠ q → (extColumns t p ∩ extColumns t q).card ≤ 1) ∧
    extColumns t 18 = ∅ ∧ (∀ j, (missing t j).card = 2) ∧
    (∀ i j, missing t i = missing t j → i = j) ∧
    (∀ i j, i ≠ j → (missing t i ∩ missing t j).Nonempty) ∧
    ∀ i p, ¬ missing t i ⊆ extColumns t p := by
  revert t
  decide +kernel

theorem no_exterior (t : Fin 2) : ¬ Extends (extKey t) := by
  rintro ⟨A, s, pl, prof, h, v, e, eq⟩
  let C (p : Pt) := univ.filter fun i => A (h i).val (v p).val = true
  obtain ⟨fam, row5, pair, empty, two, diff, common, absent⟩ := ext_data t
  obtain ⟨rows, lin, _⟩ := extract A s pl prof h v
  obtain ⟨g, hg⟩ := align C (extColumns t) rows lin row5 pair e (fam.symm ▸ eq)
  let H : Fin 6 ↪ Fin 111 := (e.trans h).toEmbedding.trans (Function.Embedding.subtype _)
  let V (p : Pt) := (v (g p)).val
  let hv (q : Fin 111) := univ.filter fun i => A (H i) q = true
  have atV (p : Pt) : hv (V p) = extColumns t p := by
    rw [← hg p]
    ext i
    change i ∈ univ.filter (fun i => A (h (e i)).val (V p) = true) ↔ _
    simp [C, V, mem_map_equiv]
  let base := V 18
  have baseIn : base ∈ s := (v (g 18)).property
  have baseEmpty : hv base = ∅ := (atV 18).trans empty
  let meds (q : Fin 111) := univ.filter fun l => trace A s l = 3 ∧ A l q = true
  have balance (q : Fin 111) : (meds q).card + 2*(hv q).card = if q ∈ s then 9 else 4 := by
    have same : (hv q).card = (univ.filter fun l => trace A s l = 5 ∧ A l q = true).card := by
      apply card_bij (fun i _ => H i)
      · intro i hi
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (h (e i)).property).2, (mem_filter.mp hi).2⟩
      · exact fun _ _ _ _ hEq => H.injective hEq
      · intro l hl
        obtain ⟨heavy, on⟩ := (mem_filter.mp hl).2
        let x : ↥(lines A s 5) := ⟨l, mem_filter.mpr ⟨mem_univ _, heavy⟩⟩
        let i := (e.trans h).symm x
        have hi : H i = l := congrArg Subtype.val ((e.trans h).apply_symm_apply x)
        exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi ▸ on⟩, hi⟩
    rw [same]
    exact prof.2.2.2 q
  let pencil := univ.filter fun l => A l base = true
  let rest := pencil \ meds base
  have nine := balance base
  rw [if_pos baseIn, baseEmpty, card_empty] at nine
  have baseDeg : pencil.card = 11 := pl.2.1 base
  apply exterior_pigeonhole A H (s : Set (Fin 111)) base baseIn pl.2.2.1 pl.2.2.2 _ rest _ _
    (missing t) two (fun {_ _} he => diff _ _ he) common
  · intro i p pin sub
    let x := g.symm (v.symm ⟨p, pin⟩)
    have hx : V x = p := by simp [V, x]
    apply absent i x
    rw [← atV, hx]
    exact sub
  · intro a on
    have mem : a ∈ hv base := mem_filter.mpr ⟨mem_univ _, on⟩
    rw [baseEmpty] at mem
    exact notMem_empty _ mem
  · have sub : meds base ⊆ pencil := fun l hl => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hl).2.2⟩
    change (pencil \ meds base).card ≤ 2
    rw [card_sdiff_of_subset sub, baseDeg]
    omega
  · intro q out
    change q ∉ s at out
    dsimp only
    intro ge
    change 2 ≤ (hv q).card at ge
    have deg := balance q
    rw [if_neg out] at deg
    refine ⟨(by change (hv q).card ≤ 2; omega), ?_⟩
    intro l lb lq
    apply mem_sdiff.mpr
    refine ⟨mem_filter.mpr ⟨mem_univ _, lb⟩, ?_⟩
    intro med
    have pos : 0 < (meds q).card :=
      card_pos.mpr ⟨l, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp med).2.1, lq⟩⟩
    omega

end A2Bounds

/- The self-duality argument is from the project's R1.H2.R2.H1 proof. -/

namespace RequiredWeights
open Matrix Finset


namespace OrderSix

variable {n : ℕ}

private def incidenceMatrix (incidence : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if incidence i j = true then 1 else 0

lemma incidence_gram (incidence : Fin n → Fin n → Bool) (size : ℕ)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = size)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true) :
    incidenceMatrix incidence * (incidenceMatrix incidence)ᵀ =
      Matrix.of (fun i j => if i = j then (size : ℤ) else 1) := by
  ext i j
  rw [Matrix.mul_apply]
  change ∑ k, (if incidence i k = true then (1 : ℤ) else 0) *
    (if incidence j k = true then 1 else 0) = (if i = j then (size : ℤ) else 1)
  calc
    _ = ∑ k, if incidence i k = true ∧ incidence j k = true then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hi : incidence i k = true <;> by_cases hj : incidence j k = true <;> simp [hi, hj]
    _ = ((Finset.univ.filter fun k => incidence i k = true ∧ incidence j k = true).card : ℤ) := by
      rw [← Finset.sum_filter]
      simp
    _ = _ := by
      by_cases hij : i = j
      · subst j
        simp [rowSize]
      · obtain ⟨point, onBoth, unique⟩ := rowPairs i j hij
        have filter_eq : (Finset.univ.filter fun k => incidence i k = true ∧ incidence j k = true) =
            {point} := by
          ext candidate
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨unique candidate, fun equal => equal ▸ onBoth⟩
        simp [filter_eq, hij]

lemma incidence_row_sum (incidence : Fin n → Fin n → Bool) (size : ℕ)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = size) (i : Fin n) :
    ∑ j, incidenceMatrix incidence i j = (size : ℤ) := by
  change ∑ j, (if incidence i j = true then (1 : ℤ) else 0) = _
  rw [← Finset.sum_filter]
  simp [rowSize]

private def onesMatrix {R : Type} [One R] : Matrix (Fin n) (Fin n) R := Matrix.of fun _ _ => 1

lemma onesMatrix_mulVec {R : Type} [CommRing R] (x : Fin n → R) :
    onesMatrix *ᵥ x = fun _ => ∑ j, x j := by
  ext i
  simp [onesMatrix, Matrix.mulVec, dotProduct]

end OrderSix

open Matrix Finset

namespace OrderTen

private def integerExtendedIncidence (incidence : Fin 111 → Fin 111 → Bool) :
    Matrix (Fin 111) (Fin 112) ℤ :=
  Matrix.of fun i => Fin.cons 1 (fun j => OrderSix.incidenceMatrix incidence i j)

private def extendedIncidence (incidence : Fin 111 → Fin 111 → Bool) :
    Matrix (Fin 111) (Fin 112) (ZMod 2) :=
  (integerExtendedIncidence incidence).map (Int.castRingHom (ZMod 2))

lemma extendedIncidence_gram_zero (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = 11)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true) :
    extendedIncidence incidence * (extendedIncidence incidence)ᵀ = 0 := by
  let A := OrderSix.incidenceMatrix incidence
  have gram : A * Aᵀ = Matrix.of (fun i j => if i = j then (11 : ℤ) else 1) :=
    OrderSix.incidence_gram incidence 11 rowSize rowPairs
  ext i j
  have entry : ∑ k, A i k * A j k = (if i = j then (11 : ℤ) else 1) := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply] using
      congrFun (congrFun gram i) j
  have reduced := congrArg (Int.castRingHom (ZMod 2)) entry
  rw [map_sum] at reduced
  simp only [map_mul] at reduced
  change (∑ k, (A i k : ZMod 2) * (A j k : ZMod 2)) =
    ((if i = j then (11 : ℤ) else 1 : ℤ) : ZMod 2) at reduced
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [Matrix.transpose_apply, extendedIncidence, Matrix.map_apply, integerExtendedIncidence,
    Matrix.of_apply, Fin.cons_zero,
    Fin.cons_succ, Matrix.zero_apply]
  change ((1 : ℤ) : ZMod 2) * ((1 : ℤ) : ZMod 2) +
    (∑ k, (A i k : ZMod 2) * (A j k : ZMod 2)) = 0
  rw [reduced]
  by_cases eq : i = j
  · simp only [eq, if_true]
    decide
  · simp only [if_neg eq]
    decide

-- The columns of the transpose generate the binary code of the extended incidence matrix.
lemma extended_row_code_isotropic (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = 11)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true)
    (x y : Fin 111 → ZMod 2) :
    ((extendedIncidence incidence)ᵀ *ᵥ x) ⬝ᵥ ((extendedIncidence incidence)ᵀ *ᵥ y) = 0 := by
  let B := extendedIncidence incidence
  have gram : B * Bᵀ = 0 := extendedIncidence_gram_zero incidence rowSize rowPairs
  change (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ y) = 0
  have pairing : (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ y) = x ⬝ᵥ ((B * Bᵀ) *ᵥ y) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec x, mulVec_transpose]
  rw [pairing, gram, Matrix.zero_mulVec, dotProduct_zero]

lemma binary_values : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

lemma hammingNorm_sum_indicator {I : Type} [Fintype I] (u : I → ZMod 2) :
    hammingNorm u = ∑ i, if u i ≠ 0 then (1 : ℕ) else 0 := by
  rw [← Finset.sum_filter]
  simp [hammingNorm]

lemma extended_row_weight (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = 11) (i : Fin 111) :
    hammingNorm (extendedIncidence incidence i) = 12 := by
  rw [hammingNorm_sum_indicator, Fin.sum_univ_succ]
  simp only [extendedIncidence, Matrix.map_apply, integerExtendedIncidence, Matrix.of_apply,
    Fin.cons_zero, Fin.cons_succ]
  change (if ((1 : ℤ) : ZMod 2) ≠ 0 then (1 : ℕ) else 0) +
    (∑ j, if (OrderSix.incidenceMatrix incidence i j : ZMod 2) ≠ 0 then (1 : ℕ) else 0) = 12
  have tail : (∑ j, if (OrderSix.incidenceMatrix incidence i j : ZMod 2) ≠ 0 then (1 : ℕ) else 0) =
      (Finset.univ.filter fun j => incidence i j = true).card := by
    have indicator (j : Fin 111) :
        (if (OrderSix.incidenceMatrix incidence i j : ZMod 2) ≠ 0 then (1 : ℕ) else 0) =
          (if incidence i j = true then 1 else 0) := by
      by_cases bit : incidence i j = true <;> simp [OrderSix.incidenceMatrix, bit]
    simp_rw [indicator]
    rw [← Finset.sum_filter]
    simp
  rw [tail, rowSize]
  decide

lemma overlap_even {I : Type} [Fintype I] (x y : I → ZMod 2) (orthogonal : x ⬝ᵥ y = 0) :
    2 ∣ (Finset.univ.filter fun j => x j ≠ 0 ∧ y j ≠ 0).card := by
  have dot_eq : x ⬝ᵥ y = ((Finset.univ.filter fun j => x j ≠ 0 ∧ y j ≠ 0).card : ZMod 2) := by
    calc
      _ = ∑ i, if x i ≠ 0 ∧ y i ≠ 0 then (1 : ZMod 2) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        rcases binary_values (x i) with hx | hx <;> rcases binary_values (y i) with hy | hy <;>
          simp [hx, hy]
      _ = _ := by rw [← Finset.sum_filter]; simp
  rw [dot_eq] at orthogonal
  exact (ZMod.natCast_eq_zero_iff _ 2).mp orthogonal

lemma weight_add_of_orthogonal {I : Type} [Fintype I] (x y : I → ZMod 2)
    (orthogonal : x ⬝ᵥ y = 0) (hx : 4 ∣ hammingNorm x) (hy : 4 ∣ hammingNorm y) :
    4 ∣ hammingNorm (x + y) := by
  have indicator (i : I) :
      (if (x + y) i ≠ 0 then (1 : ℕ) else 0) + 2 * (if x i ≠ 0 ∧ y i ≠ 0 then 1 else 0) =
        (if x i ≠ 0 then 1 else 0) + (if y i ≠ 0 then 1 else 0) := by
    rcases binary_values (x i) with h | h <;> rcases binary_values (y i) with k | k <;>
      simp [Pi.add_apply, h, k, show (1 : ZMod 2) + 1 = 0 by decide]
  have count := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => indicator i)
  have overlapSum : (∑ j, if x j ≠ 0 ∧ y j ≠ 0 then (1 : ℕ) else 0) =
      (Finset.univ.filter fun j => x j ≠ 0 ∧ y j ≠ 0).card := by
    rw [← Finset.sum_filter]
    simp
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at count
  rw [← hammingNorm_sum_indicator (x + y), ← hammingNorm_sum_indicator x,
    ← hammingNorm_sum_indicator y, overlapSum] at count
  have overlap := overlap_even x y orthogonal
  omega

-- Every word of the extended binary incidence code has weight divisible by four.
lemma extended_code_doubly_even (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = 11)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true)
    (a : Fin 111 → ZMod 2) : 4 ∣ hammingNorm ((extendedIncidence incidence)ᵀ *ᵥ a) := by
  let B := extendedIncidence incidence
  have membership : Bᵀ *ᵥ a ∈ Submodule.span (ZMod 2) (Set.range Bᵀ.col) := by
    rw [← Matrix.range_mulVecLin]
    exact ⟨a, rfl⟩
  refine Submodule.span_induction (p := fun x _ => 4 ∣ hammingNorm x) ?_ ?_ ?_ ?_ membership
  · rintro _ ⟨i, rfl⟩
    change 4 ∣ hammingNorm (extendedIncidence incidence i)
    rw [extended_row_weight incidence rowSize]
    decide
  · simp
  · intro x y hx hy hweightX hweightY
    rw [← Matrix.range_mulVecLin] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact weight_add_of_orthogonal _ _
      (extended_row_code_isotropic incidence rowSize rowPairs a b) hweightX hweightY
  · intro c x _ h
    rcases binary_values c with rfl | rfl <;> simp [h]

lemma integerExtended_gram (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = 11)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true) :
    integerExtendedIncidence incidence * (integerExtendedIncidence incidence)ᵀ =
      (10 : ℤ) • 1 + (2 : ℤ) • OrderSix.onesMatrix := by
  let A := OrderSix.incidenceMatrix incidence
  have gram : A * Aᵀ = Matrix.of (fun i j => if i = j then (11 : ℤ) else 1) :=
    OrderSix.incidence_gram incidence 11 rowSize rowPairs
  ext i j
  have entry : ∑ k, A i k * A j k = (if i = j then (11 : ℤ) else 1) := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply] using
      congrFun (congrFun gram i) j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  change 1 * 1 + (∑ k, A i k * A j k) = 10 * (1 : Matrix (Fin 111) (Fin 111) ℤ) i j + 2 * 1
  rw [entry]
  by_cases eq : i = j <;> simp [Matrix.one_apply, eq]

lemma integerExtended_pairing (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = 11)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true)
    (x y : Fin 111 → ℤ) :
    ((integerExtendedIncidence incidence)ᵀ *ᵥ x) ⬝ᵥ ((integerExtendedIncidence incidence)ᵀ *ᵥ y) =
      10 * (x ⬝ᵥ y) + 2 * ((∑ j, x j) * ∑ j, y j) := by
  let B := integerExtendedIncidence incidence
  change _ = _
  have pairing : (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ y) = x ⬝ᵥ ((B * Bᵀ) *ᵥ y) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec x, mulVec_transpose]
  rw [pairing, integerExtended_gram incidence rowSize rowPairs, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, OrderSix.onesMatrix_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul, dotProduct, ← Finset.sum_mul]

lemma integerExtended_head (incidence : Fin 111 → Fin 111 → Bool) (x : Fin 111 → ℤ) :
    ((integerExtendedIncidence incidence)ᵀ *ᵥ x) 0 = ∑ i, x i := by
  simp [Matrix.mulVec, integerExtendedIncidence, dotProduct]

-- A lifted kernel vector has even image coordinates, including its coordinate sum.
lemma extended_kernel_lift (incidence : Fin 111 → Fin 111 → Bool)
    (x : Fin 111 → ZMod 2) (hx : (extendedIncidence incidence)ᵀ *ᵥ x = 0) :
    ∃ u : Fin 112 → ℤ,
      (integerExtendedIncidence incidence)ᵀ *ᵥ (fun i => (x i).val) = (2 : ℤ) • u := by
  let X : Fin 111 → ℤ := fun i => (x i).val
  let B := integerExtendedIncidence incidence
  have reduce_X : (fun i => (X i : ZMod 2)) = x := by
    funext i
    simp [X]
  have each (j : Fin 112) : (2 : ℤ) ∣ (Bᵀ *ᵥ X) j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    have cast := RingHom.map_mulVec (Int.castRingHom (ZMod 2)) Bᵀ X j
    change ((Bᵀ *ᵥ X) j : ZMod 2) =
      (((extendedIncidence incidence)ᵀ) *ᵥ (fun i => (X i : ZMod 2))) j at cast
    rw [reduce_X, hx] at cast
    exact cast
  choose u hu using each
  exact ⟨u, funext hu⟩

-- The two lifted images have pairing divisible by four. The Gram identity then
-- forces the original pairing of the kernel vectors to vanish modulo two.
lemma extended_kernel_isotropic (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = 11)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true)
    (x y : Fin 111 → ZMod 2)
    (hx : (extendedIncidence incidence)ᵀ *ᵥ x = 0)
    (hy : (extendedIncidence incidence)ᵀ *ᵥ y = 0) : x ⬝ᵥ y = 0 := by
  let X : Fin 111 → ℤ := fun i => (x i).val
  let Y : Fin 111 → ℤ := fun i => (y i).val
  obtain ⟨u, hu⟩ := extended_kernel_lift incidence x hx
  obtain ⟨v, hv⟩ := extended_kernel_lift incidence y hy
  have headX : (∑ i, X i) = 2 * u 0 :=
    (integerExtended_head incidence X).symm.trans (congrFun hu 0)
  have headY : (∑ i, Y i) = 2 * v 0 :=
    (integerExtended_head incidence Y).symm.trans (congrFun hv 0)
  have pairing := integerExtended_pairing incidence rowSize rowPairs X Y
  change (integerExtendedIncidence incidence)ᵀ *ᵥ X = (2 : ℤ) • u at hu
  change (integerExtendedIncidence incidence)ᵀ *ᵥ Y = (2 : ℤ) • v at hv
  rw [hu, hv, smul_dotProduct, dotProduct_smul, headX, headY] at pairing
  change 2 * (2 * (u ⬝ᵥ v)) = 10 * (X ⬝ᵥ Y) + 2 * ((2 * u 0) * (2 * v 0)) at pairing
  have simplified : 4 * (u ⬝ᵥ v) = 10 * (X ⬝ᵥ Y) + 8 * (u 0 * v 0) := by
    calc
      4 * (u ⬝ᵥ v) = 2 * (2 * (u ⬝ᵥ v)) := by ring
      _ = 10 * (X ⬝ᵥ Y) + 2 * ((2 * u 0) * (2 * v 0)) := pairing
      _ = _ := by ring
  have even_pairing : (2 : ℤ) ∣ X ⬝ᵥ Y := by omega
  have reduced := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr even_pairing
  change (Int.castRingHom (ZMod 2)) (X ⬝ᵥ Y) = 0 at reduced
  rw [RingHom.map_dotProduct] at reduced
  simpa [X, Y, Function.comp_def] using reduced

private def dotForm (n : ℕ) : LinearMap.BilinForm (ZMod 2) (Fin n → ZMod 2) :=
  (1 : Matrix (Fin n) (Fin n) (ZMod 2)).toBilin'

lemma dotForm_nondegenerate (n : ℕ) : (dotForm n).Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ (by simp)

lemma le_dotComplement {n : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2))
    (isotropic : ∀ x ∈ U, ∀ y ∈ U, x ⬝ᵥ y = 0) : U ≤ (dotForm n).orthogonal U := by
  intro y hy
  apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
  intro x hx
  simpa [dotForm, Matrix.toBilin'_apply', Matrix.one_mulVec] using isotropic x hx y hy

lemma isotropic_finrank_bound {n : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2))
    (isotropic : ∀ x ∈ U, ∀ y ∈ U, x ⬝ᵥ y = 0) :
    Module.finrank (ZMod 2) U ≤ n / 2 := by
  have le_rank := Submodule.finrank_mono (le_dotComplement U isotropic)
  rw [LinearMap.BilinForm.finrank_orthogonal (dotForm_nondegenerate n)] at le_rank
  have ambient : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by simp
  rw [ambient] at le_rank
  omega

lemma extended_code_self_dual (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = 11)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true) :
    let C := LinearMap.range ((extendedIncidence incidence)ᵀ).mulVecLin
    Module.finrank (ZMod 2) C = 56 ∧ C = (dotForm 112).orthogonal C := by
  let T := ((extendedIncidence incidence)ᵀ).mulVecLin
  let C := LinearMap.range T
  have apply_T (x : Fin 111 → ZMod 2) : T x = (extendedIncidence incidence)ᵀ *ᵥ x := rfl
  have kernelBound : Module.finrank (ZMod 2) (LinearMap.ker T) ≤ 111 / 2 := by
    apply isotropic_finrank_bound
    intro x hx y hy
    rw [LinearMap.mem_ker, apply_T] at hx hy
    exact extended_kernel_isotropic incidence rowSize rowPairs x y hx hy
  have imageIsotropic : ∀ x ∈ C, ∀ y ∈ C, x ⬝ᵥ y = 0 := by
    intro x hx y hy
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hx
    obtain ⟨b, hb⟩ := LinearMap.mem_range.mp hy
    rw [apply_T] at ha hb
    rw [← ha, ← hb]
    exact extended_row_code_isotropic incidence rowSize rowPairs a b
  have imageBound := isotropic_finrank_bound C imageIsotropic
  have dimensions := LinearMap.finrank_range_add_finrank_ker T
  change Module.finrank (ZMod 2) C + Module.finrank (ZMod 2) (LinearMap.ker T) = _ at dimensions
  have dimDomain : Module.finrank (ZMod 2) (Fin 111 → ZMod 2) = 111 := by simp
  rw [dimDomain] at dimensions
  have dimC : Module.finrank (ZMod 2) C = 56 := by omega
  refine ⟨dimC, Submodule.eq_of_le_of_finrank_le (le_dotComplement C imageIsotropic) ?_⟩
  rw [LinearMap.BilinForm.finrank_orthogonal (dotForm_nondegenerate 112), dimC]
  simp

private def pointSupport (w : Fin 112 → ZMod 2) : Finset (Fin 111) :=
  Finset.univ.filter fun p => w p.succ ≠ 0

private def pointsOnLine (incidence : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111)) (l : Fin 111) :
    Finset (Fin 111) :=
  S.filter fun p => incidence l p = true

lemma extended_weight_eq (w : Fin 112 → ZMod 2) :
    hammingNorm w = (if w 0 ≠ 0 then 1 else 0) + (pointSupport w).card := by
  rw [hammingNorm_sum_indicator, Fin.sum_univ_succ]
  exact congrArg (fun n : ℕ => (if w 0 ≠ 0 then 1 else 0) + n)
    (hammingNorm_sum_indicator (fun p : Fin 111 => w p.succ)).symm

lemma row_dot_word (incidence : Fin 111 → Fin 111 → Bool) (l : Fin 111) (w : Fin 112 → ZMod 2) :
    extendedIncidence incidence l ⬝ᵥ w = w 0 + ((pointsOnLine incidence (pointSupport w) l).card : ZMod 2) := by
  rw [dotProduct, Fin.sum_univ_succ]
  have head : extendedIncidence incidence l 0 = 1 := by
    simp [extendedIncidence, integerExtendedIncidence]
  rw [head, one_mul]
  have sum_eq : (∑ j : Fin 111, extendedIncidence incidence l j.succ * w j.succ) =
      ((pointsOnLine incidence (pointSupport w) l).card : ZMod 2) := by
    calc
      _ = ∑ j : Fin 111, if w j.succ ≠ 0 ∧ incidence l j = true then (1 : ZMod 2) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        change (OrderSix.incidenceMatrix incidence l j : ZMod 2) * w j.succ = _
        by_cases bit : incidence l j = true <;>
          rcases binary_values (w j.succ) with hz | hz <;>
          simp [OrderSix.incidenceMatrix, bit, hz]
      _ = _ := by
        rw [← Finset.sum_filter]
        simp [pointsOnLine, pointSupport, Finset.filter_filter, and_comm]
  exact congrArg (w 0 + ·) sum_eq


end OrderTen
namespace OrderTenWeights
lemma extendedIncidence_entry (incidence : Fin 111 → Fin 111 → Bool) (l p : Fin 111) :
    OrderTen.extendedIncidence incidence l p.succ = if incidence l p = true then 1 else 0 := by
  change (OrderSix.incidenceMatrix incidence l p : ZMod 2) = _
  by_cases bit : incidence l p = true <;> simp [OrderSix.incidenceMatrix, bit]

lemma extendedIncidence_head (incidence : Fin 111 → Fin 111 → Bool) (l : Fin 111) :
    OrderTen.extendedIncidence incidence l 0 = 1 := by
  simp [OrderTen.extendedIncidence, OrderTen.integerExtendedIncidence]


lemma extended_word_explicit (incidence : Fin 111 → Fin 111 → Bool) (a : Fin 111 → ZMod 2) :
    (OrderTen.extendedIncidence incidence)ᵀ *ᵥ a =
      Fin.cons (∑ l, a l) (fun p => ∑ l, a l * (if incidence l p = true then 1 else 0)) := by
  funext i
  refine Fin.cases ?_ (fun p => ?_) i
  · simp [Matrix.mulVec, dotProduct, extendedIncidence_head]
  · simp [Matrix.mulVec, dotProduct, extendedIncidence_entry, mul_comm]


end OrderTenWeights
end RequiredWeights

namespace Erdos723Secants

open Finset

private abbrev I := Fin 111
private abbrev Matrix₂ := I → I → Bool
private abbrev Word := I → ZMod 2

private def row (A : Matrix₂) (l p : I) : ZMod 2 := if A l p then 1 else 0
private def encode (A : Matrix₂) (a : Word) (p : I) : ZMod 2 := ∑ l, a l * row A l p
private def impulse (l : I) : Word := fun m => if m = l then 1 else 0
private def hit (x : ZMod 2) : ℕ := if x = 0 then 0 else 1
private def cross (x y : ZMod 2) : ℕ := hit x * hit y

private theorem encode_add (A : Matrix₂) (a b : Word) :
    encode A (a + b) = encode A a + encode A b := by
  ext p
  simp [encode, Pi.add_apply, add_mul, sum_add_distrib]

private theorem encode_impulse (A : Matrix₂) (l : I) : encode A (impulse l) = row A l := by
  ext p
  simp [encode, impulse, ite_mul]

private theorem norm_eq (w : Word) : hammingNorm w = ∑ p, hit (w p) := by
  rw [hammingNorm, card_filter]
  apply sum_congr rfl
  intro p _
  by_cases h : w p = 0 <;> simp [hit, h]

private theorem overlap_eq (w v : Word) :
    (univ.filter fun p => w p ≠ 0 ∧ v p ≠ 0).card = ∑ p, cross (w p) (v p) := by
  rw [card_filter]
  apply sum_congr rfl
  intro p _
  by_cases h : w p = 0 <;> by_cases k : v p = 0 <;> simp [h, k, cross, hit]

private theorem row_overlap (A : Matrix₂) {i j : I}
    (h : ∃! p, A i p = true ∧ A j p = true) :
    ∑ p, cross (row A i p) (row A j p) = 1 := by
  rw [← overlap_eq]
  obtain ⟨p, hp, unique⟩ := h
  have eq : (univ.filter fun q => row A i q ≠ 0 ∧ row A j q ≠ 0) = {p} := by
    ext q
    simpa [row] using (show (A i q = true ∧ A j q = true) ↔ q = p from
      ⟨unique q, fun e => e ▸ hp⟩)
  simp [eq]

-- With no triple intersection, inclusion-exclusion for parity stops at pairs.
private theorem local_count :
    ∀ a b c d : ZMod 2,
    ¬ (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0) → ¬ (a ≠ 0 ∧ b ≠ 0 ∧ d ≠ 0) →
    ¬ (a ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0) → ¬ (b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0) →
    hit (a + b + c + d) +
      2 * (cross a b + cross a c + cross a d + cross b c + cross b d + cross c d) =
      hit a + hit b + hit c + hit d := by
  intro a b c d h₁ h₂ h₃ h₄
  have binary (x : ZMod 2) : x = 0 ∨ x = 1 := by
    fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases binary a with rfl | rfl <;> rcases binary b with rfl | rfl <;>
    rcases binary c with rfl | rfl <;> rcases binary d with rfl | rfl <;>
    simp_all [hit, cross, show (1 : ZMod 2) + 1 = 0 by decide]

private def Triangle (A : Matrix₂) (a : Word) : Prop :=
  ∃ i j k : I, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    (∀ l ∈ ({i, j, k} : Finset I),
      (univ.filter fun p => encode A a p ≠ 0 ∧ A l p = true).card = 5) ∧
    (∀ p, encode A a p ≠ 0 →
      ¬ (A i p = true ∧ A j p = true) ∧ ¬ (A i p = true ∧ A k p = true) ∧
      ¬ (A j p = true ∧ A k p = true)) ∧
    ∀ p, ¬ (A i p = true ∧ A j p = true ∧ A k p = true)

theorem weight_sixteen_of_triangle (A : Matrix₂) (a : Word)
    (rows : ∀ l, (univ.filter fun p => A l p = true).card = 11)
    (meet : ∀ l m, l ≠ m → ∃! p, A l p = true ∧ A m p = true)
    (size : hammingNorm (encode A a) = 19) (triangle : Triangle A a) :
    ∃ b, hammingNorm (encode A b) = 16 := by
  obtain ⟨i, j, k, ij, ik, jk, five, outside, nonconcurrent⟩ := triangle
  let w := encode A a
  have hrs (l : I) : (∑ p, hit (row A l p)) = 11 := by
    rw [← norm_eq]
    simpa [hammingNorm, row] using rows l
  have five' (l : I) (hl : l ∈ ({i,j,k} : Finset I)) :
      (∑ p, cross (w p) (row A l p)) = 5 := by
    rw [← overlap_eq]
    simpa [w, row] using five l hl
  let v := w + row A i + row A j + row A k
  have pointwise (p : I) := local_count (w p) (row A i p) (row A j p) (row A k p)
    (by rintro ⟨hw, hi, hj⟩; exact (outside p hw).1 (by simpa [row] using And.intro hi hj))
    (by rintro ⟨hw, hi, hk⟩; exact (outside p hw).2.1 (by simpa [row] using And.intro hi hk))
    (by rintro ⟨hw, hj, hk⟩; exact (outside p hw).2.2 (by simpa [row] using And.intro hj hk))
    (by simpa [row] using nonconcurrent p)
  have count := sum_congr (s₁ := univ) rfl fun p _ => pointwise p
  simp only [sum_add_distrib, ← mul_sum] at count
  have hw : (∑ p, hit (w p)) = 19 := (norm_eq w).symm.trans size
  have hv : hammingNorm v = 16 := by
    rw [norm_eq]
    change (∑ p, hit (w p + row A i p + row A j p + row A k p)) = 16
    rw [hw, hrs, hrs, hrs, five' i (by simp), five' j (by simp), five' k (by simp),
      row_overlap A (meet i j ij), row_overlap A (meet i k ik), row_overlap A (meet j k jk)]
      at count
    omega
  refine ⟨a + impulse i + impulse j + impulse k, ?_⟩
  simpa only [encode_add, encode_impulse] using hv

private def key (t : Fin 5) : Nat :=
  ![0x600161668, 0x1600161668, 0x1011200060668, 0x100201120668, 0x11401144228] t

private def labels (t : Fin 5) : Fin 6 × Fin 6 × Fin 6 :=
  ![(3,4,5), (3,4,5), (2,3,4), (1,4,5), (0,4,5)] t

private def mask (n : Fin 64) : Finset (Fin 6) := univ.filter fun i => n.val.testBit i.val

private theorem keys_checked (t : Fin 5) :
    let i := (labels t).1
    let j := (labels t).2.1
    let k := (labels t).2.2
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ n : Fin 64, (key t).testBit n.val = true →
      ¬ (i ∈ mask n ∧ j ∈ mask n) ∧ ¬ (i ∈ mask n ∧ k ∈ mask n) ∧
      ¬ (j ∈ mask n ∧ k ∈ mask n) := by
  revert t
  decide +kernel

private def heavyAt (A : Matrix₂) (h : Fin 6 ↪ I) (p : I) : Finset (Fin 6) :=
  univ.filter fun i => A (h i) p = true

theorem triangle_of_recorded_key (A : Matrix₂) (a : Word) (h : Fin 6 ↪ I) (t : Fin 5)
    (five : ∀ i, (univ.filter fun p => encode A a p ≠ 0 ∧ A (h i) p = true).card = 5)
    (extBound : ∀ p, encode A a p = 0 → (heavyAt A h p).card ≤ 2)
    (recorded : ∀ p, encode A a p ≠ 0 → 2 ≤ (heavyAt A h p).card →
      ∃ n : Fin 64, (key t).testBit n.val = true ∧
        heavyAt A h p = univ.filter fun i => n.val.testBit i.val) : Triangle A a := by
  let i := (labels t).1
  let j := (labels t).2.1
  let k := (labels t).2.2
  obtain ⟨ij, ik, jk, test⟩ := keys_checked t
  change i ≠ j at ij
  change i ≠ k at ik
  change j ≠ k at jk
  have sep (p : I) (on : encode A a p ≠ 0) (u v : Fin 6) (ne : u ≠ v)
      (ok : ∀ n : Fin 64, (key t).testBit n.val = true → ¬ (u ∈ mask n ∧ v ∈ mask n)) :
      ¬ (A (h u) p = true ∧ A (h v) p = true) := by
    rintro ⟨hu, hv⟩
    have memU : u ∈ heavyAt A h p := mem_filter.mpr ⟨mem_univ _, hu⟩
    have memV : v ∈ heavyAt A h p := mem_filter.mpr ⟨mem_univ _, hv⟩
    obtain ⟨n, hn, eq⟩ := recorded p on (one_lt_card_iff.mpr ⟨u, v, memU, memV, ne⟩)
    change heavyAt A h p = mask n at eq
    rw [eq] at memU memV
    exact ok n hn ⟨memU, memV⟩
  have onPair p hp := sep p hp i j ij fun n hn => (test n hn).1
  refine ⟨h i, h j, h k, h.injective.ne ij, h.injective.ne ik, h.injective.ne jk, ?_, ?_, ?_⟩
  · intro l hl
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl | rfl <;> apply five
  · intro p hp
    exact ⟨onPair p hp, sep p hp i k ik (fun n hn => (test n hn).2.1),
      sep p hp j k jk (fun n hn => (test n hn).2.2)⟩
  · intro p ⟨pi, pj, pk⟩
    by_cases out : encode A a p = 0
    · have lo : ({i,j,k} : Finset (Fin 6)) ⊆ heavyAt A h p := by
        intro l hl
        simp only [mem_insert, mem_singleton] at hl
        rcases hl with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, pi⟩
        · exact mem_filter.mpr ⟨mem_univ _, pj⟩
        · exact mem_filter.mpr ⟨mem_univ _, pk⟩
      have sz : ({i,j,k} : Finset (Fin 6)).card = 3 :=
        by rw [card_insert_of_notMem (by simp [ij, ik]), card_pair jk]
      have := card_le_card lo
      have := extBound p out
      omega
    · exact onPair p out ⟨pi,pj⟩

end Erdos723Secants

namespace A2Dual

open Finset Matrix A2Bounds Erdos723Secants RequiredWeights

theorem word_of_profile (A : Inc) (s : Finset I) (pl : plane A) (prof : profile A s) :
    ∃ a : Word, ∀ p, encode A a p ≠ 0 ↔ p ∈ s := by
  let w : Fin 112 → ZMod 2 := Fin.cons 1 (fun p => if p ∈ s then 1 else 0)
  let E := OrderTen.extendedIncidence A
  let C := LinearMap.range Eᵀ.mulVecLin
  have dual : C = (OrderTen.dotForm 112).orthogonal C :=
    (OrderTen.extended_code_self_dual A pl.1 pl.2.2.1).2
  have support : OrderTen.pointSupport w = s := by
    ext p
    by_cases mem : p ∈ s <;> simp [OrderTen.pointSupport, w, mem]
  have orth : E *ᵥ w = 0 := by
    funext l
    change OrderTen.extendedIncidence A l ⬝ᵥ w = 0
    rw [OrderTen.row_dot_word, support]
    change 1 + ((trace A s l : Nat) : ZMod 2) = 0
    rcases prof.2.1 l with h | h | h <;> rw [h] <;> decide
  have belongs : w ∈ C := by
    rw [dual, LinearMap.BilinForm.mem_orthogonal_iff]
    intro x hx
    obtain ⟨b, rfl⟩ := LinearMap.mem_range.mp hx
    change OrderTen.dotForm 112 (Eᵀ *ᵥ b) w = 0
    simp only [OrderTen.dotForm, Matrix.toBilin'_apply', Matrix.one_mulVec]
    simpa only [orth, dotProduct_zero, mulVec_transpose] using (dotProduct_mulVec b E w).symm
  obtain ⟨a, ha⟩ := LinearMap.mem_range.mp belongs
  change (OrderTen.extendedIncidence A)ᵀ *ᵥ a = w at ha
  rw [OrderTenWeights.extended_word_explicit] at ha
  refine ⟨a, fun p => ?_⟩
  have val := congrFun ha p.succ
  change encode A a p = (if p ∈ s then 1 else 0) at val
  by_cases mem : p ∈ s <;> simp [val, mem]

theorem sixteen_of_key (t : Fin 5) (hExt : Extends (key t)) :
    ¬ OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2.H3 := by
  intro no16
  obtain ⟨A,s,pl,prof,h,v,e,eq⟩ := hExt
  obtain ⟨a, supp⟩ := word_of_profile A s pl prof
  let H : Fin 6 ↪ I := (e.trans h).toEmbedding.trans (Function.Embedding.subtype _)
  let C (j : Pt) := univ.filter fun i => A (h i).val (v j).val = true
  have transport (j : Pt) : (heavyAt A H (v j).val).map e.toEmbedding = C j := by
    ext i
    simp [H, C, heavyAt, mem_map_equiv]
  have size : hammingNorm (encode A a) = 19 := by
    have setEq : (univ.filter fun p => encode A a p ≠ 0) = s := by ext p; simp [supp]
    change (univ.filter fun p => encode A a p ≠ 0).card = 19
    rw [setEq, prof.1]
  have triangle : Triangle A a := by
    apply triangle_of_recorded_key A a H t
    · intro i
      have f : (univ.filter fun p => encode A a p ≠ 0 ∧ A (H i) p = true) =
          s.filter fun p => A (H i) p = true := by ext p; simp [supp]
      rw [f]
      exact (mem_filter.mp (h (e i)).property).2
    · intro p out
      have outside : p ∉ s := fun hp => (supp p).mpr hp out
      have le : (heavyAt A H p).card ≤
          (univ.filter fun l => trace A s l = 5 ∧ A l p = true).card :=
        card_le_card_of_injOn H (fun i hi => mem_filter.mpr
          ⟨mem_univ _, (mem_filter.mp (h (e i)).property).2, (mem_filter.mp hi).2⟩) H.injective.injOn
      have deg := prof.2.2.2 p
      rw [if_neg outside] at deg
      omega
    · intro p hp ge
      let j := v.symm ⟨p, (supp p).mp hp⟩
      have val : (v j).val = p := congrArg Subtype.val (v.apply_symm_apply _)
      rw [← val] at ge ⊢
      have sizeC : 2 ≤ (C j).card := by rw [← transport, card_map]; exact ge
      have member : C j ∈ shared C := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, sizeC⟩)
      change shared C = (family (key t)).image (fun s => s.image e) at eq
      rw [eq] at member
      obtain ⟨b, hb, eqB⟩ := mem_image.mp member
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hb
      refine ⟨n, (mem_filter.mp hn).2, ?_⟩
      apply map_injective e.toEmbedding
      rw [transport, ← eqB, map_eq_image]
      rfl
  obtain ⟨b, wb⟩ := weight_sixteen_of_triangle A a pl.1 pl.2.2.1 size triangle
  exact no16 A pl.1 pl.2.1 pl.2.2.1 pl.2.2.2 ⟨b, wb⟩

end A2Dual


namespace A2Bounds

open Finset

private def cert0 : Witness := ⟨0x10200161668, #[3, 5, 6, 9, 10, 12, 17, 18, 20, 33, 40, 2, 4, 8, 16, 16, 32, 32, 32], #[20548224129466368, 20548224129437696, 20548224263651840, 39659746885696, 39651155116040, 39591010893825, 20548224129470464, 20548224263684608, 20548224263655936, 39659746885696, 39659747147849, 20548224263684608, 20548224263655936, 39659747147849, 20548224263688704, 20548224263688704, 39659747147849, 39659747147849, 39659747147849], 2⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
private theorem ok0 : Check cert0 := by unfold Check; decide +kernel

private def cert1 : Witness := ⟨0x1000600061668, #[3, 5, 6, 9, 10, 12, 17, 18, 33, 34, 48, 4, 4, 8, 8, 16, 16, 32, 32], #[20582858745708544, 20582858882023424, 20582858762747904, 20582858882023424, 20582858762747904, 20582858899062784, 5025111773248, 5025111769608, 5025111773248, 5025111769608, 5025111773769, 20582858899062784, 20582858899062784, 20582858899062784, 20582858899062784, 5025111773769, 5025111773769, 5025111773769, 5025111773769], 2⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
private theorem ok1 : Check cert1 := by unfold Check; decide +kernel

private def cert2 : Witness := ⟨0x10000600061668, #[3, 5, 6, 9, 10, 12, 17, 18, 33, 34, 52, 4, 8, 8, 16, 16, 32, 32, 0], #[41175766641213440, 41175748660174848, 41175748421616640, 41174532110680192, 41174531872129040, 41174511743664130, 41096600998715520, 41096600763827216, 36109215990882432, 36109215987205136, 18016253935367681, 41175748694254594, 41174532144758930, 41174532144758930, 41096601032270994, 41096601032270994, 36109215991407762, 36109215991407762, 5146969928967314], 6⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
private theorem ok2 : Check cert2 := by unfold Check; decide +kernel

private def cert3 : Witness := ⟨0x1001200061668, #[3, 5, 6, 9, 10, 12, 17, 18, 33, 36, 48, 2, 4, 8, 8, 16, 16, 32, 32], #[20582858879926272, 20582858747805696, 20582858762747904, 20582858882023424, 20582858896965632, 20582858764845056, 5025111773248, 5016521835016, 5025111773248, 4956392264193, 5025111773769, 20582858896965632, 20582858764845056, 20582858899062784, 20582858899062784, 5025111773769, 5025111773769, 5025111773769, 5025111773769], 2⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
private theorem ok3 : Check cert3 := by unfold Check; decide +kernel

private def cert4 : Witness := ⟨0x10000200061668, #[3, 5, 6, 9, 10, 12, 17, 18, 33, 52, 2, 4, 8, 8, 16, 16, 32, 32, 32], #[20587255852695552, 20587255720574976, 20587255735517184, 20587255854792704, 20587255869734912, 20587255737614336, 628139003968, 627065258504, 628139003968, 619549037057, 20587255869734912, 20587255737614336, 20587255871832064, 20587255871832064, 628139004489, 628139004489, 628139004489, 628139004489, 628139004489], 2⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
private theorem ok4 : Check cert4 := by unfold Check; decide +kernel

private def cert5 : Witness := ⟨0x610060668, #[3, 5, 6, 9, 10, 17, 18, 28, 33, 34, 4, 4, 8, 8, 16, 16, 32, 32, 32], #[41175767716986880, 41175748656504832, 41175748421157888, 41174531033268352, 41174530797928464, 41096603146133632, 41096602911245328, 61643020352618497, 80421121958016, 80421121491984, 41175748690125826, 41175748690125826, 41174531066888338, 41174531066888338, 41096603179689106, 41096603179689106, 80421122024594, 80421122024594, 80421122024594], 6⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
private theorem ok5 : Check cert5 := by unfold Check; decide +kernel

private def cert6 : Witness := ⟨0x1210060668, #[3, 5, 6, 9, 10, 17, 18, 28, 33, 36, 2, 4, 8, 8, 16, 16, 32, 32, 32], #[41175765837938688, 41175750535553024, 41175748421157888, 41174531033268352, 41174528918880272, 41096603146133632, 41096601032197136, 61643021023707137, 80421121958016, 80403935863810, 41175765871559696, 41175750569174018, 41174531066888338, 41174531066888338, 41096603179689106, 41096603179689106, 80421122024594, 80421122024594, 80421122024594], 6⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
private theorem ok6 : Check cert6 := by unfold Check; decide +kernel

private def cert7 : Witness := ⟨0x100001200060668, #[3, 5, 6, 9, 10, 17, 18, 33, 36, 56, 2, 4, 4, 8, 8, 16, 16, 32, 32], #[20587882934697984, 20587806682517504, 20587805744857600, 20582936072159296, 20582935000285192, 20271224525426752, 20271223453778440, 321685534543936, 321608225165825, 78383153289, 20587882936828424, 20587806684647937, 20587806684647937, 20582936074289225, 20582936074289225, 20271224527524425, 20271224527524425, 321685534577225, 321685534577225], 3⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
private theorem ok7 : Check cert7 := by unfold Check; decide +kernel

private def cert8 : Witness := ⟨0x1000000200060668, #[3, 5, 6, 9, 10, 17, 18, 33, 60, 2, 4, 4, 8, 8, 16, 16, 32, 32, 32], #[20587883874222080, 20587874328252416, 20587874195898880, 20587265516634176, 20587265384284168, 20548301573066816, 20548301440942600, 40210692051008, 268435457, 20587883893129736, 20587874330382849, 20587874330382849, 20587265518764105, 20587265518764105, 20548301575164489, 20548301575164489, 40210692084297, 40210692084297, 40210692084297], 3⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
private theorem ok8 : Check cert8 := by unfold Check; decide +kernel

private def cert9 : Witness := ⟨0x4000210020668, #[3, 5, 6, 9, 10, 17, 28, 33, 50, 2, 4, 4, 8, 8, 16, 16, 32, 32, 32], #[41175767715151872, 41175748706312192, 41175748391797760, 41174531049521280, 41174530768568336, 41096603146133632, 61643020040142849, 80421384364160, 647466320408, 41175767719412752, 41175748710573058, 41175748710573058, 41174531053781138, 41174531053781138, 41096603150328978, 41096603150328978, 80421384430738, 80421384430738, 80421384430738], 6⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
private theorem ok9 : Check cert9 := by unfold Check; decide +kernel

private def cert10 : Witness := ⟨0x2011001100668, #[3, 5, 6, 9, 10, 20, 24, 36, 40, 49, 1, 2, 2, 4, 8, 16, 16, 32, 32], #[41175610986921984, 41174666089865216, 41174514021172224, 41166969478643840, 41166817409957904, 40541349539226626, 40533652928462994, 642271557460994, 634574975598738, 5179730571456, 41175765605752960, 41175613537059856, 41175613537059856, 41174668371567618, 41166971760345234, 40542449055048850, 40542449055048850, 643371069154450, 643371069154450], 6⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
private theorem ok10 : Check cert10 := by unfold Check; decide +kernel

private def cert11 : Witness := ⟨0x2100001100668, #[3, 5, 6, 9, 10, 20, 24, 44, 49, 1, 2, 2, 4, 8, 16, 16, 32, 32, 32], #[41175748394418176, 41175630276468736, 41175611267875840, 41174668203327616, 41174649194741776, 41096465707181058, 41095503634497682, 39611543846915, 647466332352, 41175767717585024, 41175748713186320, 41175748713186320, 41175630561682434, 41174668488540306, 41096603148231826, 41096603148231826, 80421384168594, 80421384168594, 80421384168594], 6⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
private theorem ok11 : Check cert11 := by unfold Check; decide +kernel

private def cert12 : Witness := ⟨0x2000401144228, #[3, 5, 9, 14, 18, 20, 24, 34, 49, 1, 2, 4, 4, 8, 8, 16, 32, 32, 32], #[20587882783997952, 20587806550396928, 20582936057253888, 20582857839738880, 20552698545832008, 20552622312259649, 20547751819345929, 40209618337864, 5026185479168, 20587883859841536, 20587882934992968, 20587806701391937, 20587806701391937, 20582936208248841, 20582936208248841, 20552699621671497, 40210692084297, 40210692084297, 40210692084297], 3⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
private theorem ok12 : Check cert12 := by unfold Check; decide +kernel

private def cert13 : Witness := ⟨0x100001400144228, #[3, 5, 9, 14, 18, 20, 34, 36, 56, 1, 1, 2, 4, 8, 8, 16, 16, 32, 32], #[41175748442128384, 41175628179316736, 41165869967548416, 41165717759852544, 40542432110051472, 40542311847297154, 643354157187216, 643233898045570, 80933290011, 41175765622531072, 41175765622531072, 41175750824493200, 41175630561681538, 41165872383467538, 41165872383467538, 40542449290445970, 40542449290445970, 643371337065618, 643371337065618], 6⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
private theorem ok13 : Check cert13 := by unfold Check; decide +kernel

private def cert14 : Witness := ⟨0x2010400144228, #[3, 5, 9, 14, 18, 20, 34, 40, 49, 1, 2, 4, 4, 8, 8, 16, 16, 32, 32], #[20587882785832960, 20587806550396928, 20582936055418880, 20582857839738880, 20271223571218504, 20271147335811137, 321684594786376, 316737866207241, 5026185479168, 20587883859841536, 20587882936827976, 20587806701391937, 20587806701391937, 20582936206413833, 20582936206413833, 20271224645222985, 20271224645222985, 321685668532809, 321685668532809], 3⟩
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
private theorem ok14 : Check cert14 := by unfold Check; decide +kernel

private def bad : Fin 15 → Witness := ![cert0, cert1, cert2, cert3, cert4, cert5, cert6, cert7, cert8, cert9, cert10, cert11, cert12, cert13, cert14]
private theorem bad_certified (j : Fin 15) : Check (bad j) := by
  fin_cases j
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7
  · exact ok8
  · exact ok9
  · exact ok10
  · exact ok11
  · exact ok12
  · exact ok13
  · exact ok14
end A2Bounds

open Finset A2Bounds

private def first : List Nat := [0x201161668, 0x1601161668, 0x11601161668, 0x1011601161668, 0x100001600161668, 0x10600161668, 0x1010600161668, 0x100000600161668, 0x1010200161668, 0x100000200161668, 0x1010000161668, 0x100000000161668, 0x100001200061668, 0x1011000061668, 0x100001000061668, 0x11210060668, 0x1011210060668, 0x11010060668, 0x1011010060668, 0x1000000600060668, 0x4100201120668, 0x11401120668]
private def second : List Nat := [0x1011401120668, 0x100401120668, 0x1100401120668, 0x4100001120668, 0x4010200120668, 0x4100200120668, 0x100001400120668, 0x1100400120668, 0x4100000120668, 0x1011010020668, 0x4011010020668, 0x4001010020668, 0x10040201020268, 0x10010404020268, 0x2041001040268, 0x2041010040268, 0x2040010040268, 0x2011401144228, 0x2001401144228, 0x1011440020228, 0x2400001140228, 0x2041010040228, 0x1024004201008]

set_option maxHeartbeats 4000000 in
private theorem splitKey : ∀ i : A1Closure.Ix, A1Closure.rep i ∈ first ∨
    A1Closure.rep i ∈ second ∨ (∃ t : Fin 2, A1Closure.rep i = extKey t) ∨
    (∃ j : Fin 15, A1Closure.rep i = (bad j).key) ∨
    ∃ t : Fin 5, A1Closure.rep i = Erdos723Secants.key t := by decide +kernel

def H1 : Prop := ∀ A : Inc, plane A →
  ¬ ∃ a : Erdos723Secants.Word, hammingNorm (Erdos723Secants.encode A a) = 16

def H2 : Prop := ∀ k ∈ first, ¬ Extends k
def H3 : Prop := ∀ k ∈ second, ¬ Extends k

theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1.H2 := by
  intro no16 one two A rows cols meet join
  dsimp only
  rintro ⟨s, prof⟩
  change profile A s at prof
  have pl : plane A := ⟨rows, cols, meet, join⟩
  have nH : Fintype.card (lines A s 5) = 6 := by simpa using prof.2.2.1.2.2
  have nP : Fintype.card s = 19 := by simpa using prof.1
  let h := (Fintype.equivFinOfCardEq nH).symm
  let v := (Fintype.equivFinOfCardEq nP).symm
  obtain ⟨r, lin, _⟩ := extract A s pl prof h v
  obtain ⟨i, e, eq⟩ := A1Closure.classified A1Closure.checked _ r lin
  have extendsKey : Extends (A1Closure.rep i) := by
    refine ⟨A, s, pl, prof, h, v, e, eq.trans ?_⟩
    unfold A1Closure.move A1Closure.model
    rw [map_eq_image]
    apply image_congr
    intro t _
    change t.map e.toEmbedding = t.image e
    rw [map_eq_image]; rfl
  rcases splitKey i with low | high | ⟨t, ht⟩ | ⟨j, hj⟩ | ⟨t, ht⟩
  · exact one _ low extendsKey
  · exact two _ high extendsKey
  · exact no_exterior t (ht ▸ extendsKey)
  · exact reject_extension (bad j) (A2Bounds.bad_certified j) (hj ▸ extendsKey)
  · exact A2Dual.sixteen_of_key t (ht ▸ extendsKey)
      (fun M r c m j => no16 M ⟨r,c,m,j⟩)

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R3
