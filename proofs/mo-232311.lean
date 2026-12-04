import OMAStatements.S_mo_232311
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic

-- Problem: counting Boolean functions with prescribed shortest DNF and minimum literal count
-- Upstream: formal-conjectures statements/mo-232311.lean:0 (declaration OMA.S_mo_232311.main)
-- Credit: @green-notes (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_232311

open OMA.S_mo_232311

def flip {n : ℕ} (i : Fin n) (v : Vertex n) : Vertex n :=
  fun j => if j = i then !(v i) else v j

lemma flip_apply_self {n : ℕ} (i : Fin n) (v : Vertex n) : flip i v i = !(v i) := by
  simp [flip]

lemma flip_apply_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) (v : Vertex n) : flip i v j = v j := by
  simp [flip, h]

@[simp]
lemma flip_flip {n : ℕ} (i : Fin n) (v : Vertex n) : flip i (flip i v) = v := by
  ext j
  by_cases h : j = i
  · subst h; simp [flip]
  · simp [flip, h]

lemma flip_ne {n : ℕ} (i : Fin n) (v : Vertex n) : flip i v ≠ v := by
  intro h
  have := congrFun h i
  simp [flip] at this

lemma flip_inj {n : ℕ} (i : Fin n) : Function.Injective (flip i : Vertex n → Vertex n) := by
  intro u v h
  have := congrArg (flip i) h
  simpa using this

lemma flip_eq_flip_iff {n : ℕ} {i j : Fin n} {v : Vertex n} :
    flip i v = flip j v ↔ i = j := by
  constructor
  · intro h
    by_contra hij
    have := congrFun h i
    simp [flip, hij] at this
  · rintro rfl; rfl

def parity {n : ℕ} (v : Vertex n) : Bool :=
  decide (Odd (Finset.univ.filter fun i => v i = true).card)

lemma parity_flip {n : ℕ} (i : Fin n) (v : Vertex n) : parity (flip i v) = !(parity v) := by
  classical
  let s := Finset.univ.filter fun j => v j = true
  let s' := Finset.univ.filter fun j => flip i v j = true
  have hcard : s'.card + 1 = s.card ∨ s.card + 1 = s'.card := by
    by_cases hv : v i = true
    · left
      have hs' : s' = s.erase i := by
        ext j
        by_cases hj : j = i <;> simp [s, s', flip, hj, hv]
      rw [hs', Finset.card_erase_add_one (by simp [s, hv])]
    · right
      have hvf : v i = false := Bool.eq_false_iff.mpr hv
      have hs' : s' = insert i s := by
        ext j
        by_cases hj : j = i <;> simp [s, s', flip, hj, hvf]
      rw [hs', Finset.card_insert_of_notMem (by simp [s, hvf])]
  simp only [parity]
  have hnot : ¬ (Odd s'.card ↔ Odd s.card) := by
    intro heq
    rcases hcard with h | h
    · have h0 : Odd (s'.card + 1) ↔ ¬ Odd s'.card := Nat.odd_add_one
      rw [h] at h0
      exact iff_not_self (heq.trans h0)
    · have h0 : Odd (s.card + 1) ↔ ¬ Odd s.card := Nat.odd_add_one
      rw [h] at h0
      exact iff_not_self (heq.symm.trans h0)
  by_cases hs : Odd s.card <;> by_cases hs' : Odd s'.card
  · exact False.elim (hnot (iff_of_true hs' hs))
  · rw [decide_eq_false hs', decide_eq_true hs]; rfl
  · rw [decide_eq_true hs', decide_eq_false hs]; rfl
  · exact False.elim (hnot (iff_of_false hs' hs))

def parityClass (n : ℕ) (p : Bool) : Finset (Vertex n) :=
  Finset.univ.filter fun v => parity v = p

lemma parityClass_card {n : ℕ} (hn : 0 < n) (p : Bool) :
    (parityClass n p).card = 2 ^ (n - 1) := by
  let i0 : Fin n := ⟨0, hn⟩
  have himg : (parityClass n p).image (flip i0) = parityClass n (!p) := by
    ext v
    simp only [Finset.mem_image, parityClass, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [parity_flip, hu]
    · intro hv
      refine ⟨flip i0 v, ?_, flip_flip i0 v⟩
      rw [parity_flip, hv, Bool.not_not]
  have hdisj : Disjoint (parityClass n p) (parityClass n (!p)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [parityClass, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    rw [hv1] at hv2
    cases p <;> simp at hv2
  have hunion : parityClass n p ∪ parityClass n (!p) = Finset.univ := by
    ext v
    simp only [Finset.mem_union, parityClass, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    cases parity v <;> cases p <;> simp
  have hcard_eq : (parityClass n (!p)).card = (parityClass n p).card := by
    rw [← himg, Finset.card_image_of_injective _ (flip_inj i0)]
  have hsum : (parityClass n p).card + (parityClass n (!p)).card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_add, pow_one, mul_comm]
  omega

def pointTerm {n : ℕ} (v : Vertex n) : Term n := fun i => some (v i)

lemma denote_pointTerm {n : ℕ} (v : Vertex n) : Term.denote (pointTerm v) = {v} := by
  ext u
  simp only [Term.denote, pointTerm, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, Option.some.injEq, reduceCtorEq, false_or]
  constructor
  · intro h; ext i; exact (h i).symm
  · rintro rfl i; rfl

lemma literals_pointTerm {n : ℕ} (v : Vertex n) : Term.literals (pointTerm v) = n := by
  simp [Term.literals, pointTerm]

def edgeTerm {n : ℕ} (v : Vertex n) (i : Fin n) : Term n :=
  fun j => if j = i then none else some (v j)

lemma denote_edgeTerm {n : ℕ} (v : Vertex n) (i : Fin n) :
    Term.denote (edgeTerm v i) = {v, flip i v} := by
  ext u
  rw [Term.denote, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    by_cases hu : u i = v i
    · left; ext j
      by_cases hj : j = i
      · subst hj; exact hu
      · have := h j; simp [edgeTerm, hj] at this; exact this.symm
    · right; ext j
      by_cases hj : j = i
      · subst hj; rw [flip_apply_self]; cases h1 : u j <;> cases h2 : v j <;> simp_all
      · rw [flip_apply_ne hj]; have := h j; simp [edgeTerm, hj] at this; exact this.symm
  · rintro (rfl | rfl) j
    · by_cases hj : j = i <;> simp [edgeTerm, hj]
    · by_cases hj : j = i <;> simp [edgeTerm, hj, flip]

lemma literals_edgeTerm {n : ℕ} (v : Vertex n) (i : Fin n) :
    Term.literals (edgeTerm v i) = n - 1 := by
  have h1 : (Finset.univ.filter fun j : Fin n => edgeTerm v i j ≠ none) = Finset.univ.erase i := by
    ext j
    by_cases hj : j = i <;> simp [edgeTerm, hj]
  simp [Term.literals, h1]

lemma card_vertex {n : ℕ} : (Finset.univ : Finset (Vertex n)).card = 2 ^ n := by
  simp [Fintype.card_bool, Fintype.card_fin]

lemma twoCube_cover {n : ℕ} (hn : 2 ≤ n) (s : Finset (Vertex n))
    (t : Term n) (ht_sub : Term.denote t ⊆ s) (ht_lit : Term.literals t ≤ n - 2) :
    ∃ d : DNF n, DNF.denote d = s ∧ d.card < 2 ^ (n - 1) := by
  classical
  let nones := Finset.univ.filter fun i : Fin n => t i = none
  let somes := Finset.univ.filter fun i : Fin n => t i ≠ none
  have hpart : nones.card + somes.card = n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i => t i = none)
    simpa [nones, somes] using this
  have hnon : 2 ≤ nones.card := by
    change somes.card ≤ n - 2 at ht_lit
    omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < nones.card)
  simp only [nones, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  let base : Vertex n := fun k => match t k with | some b => b | none => false
  have hbase_i : base i = false := by simp [base, hi]
  have hbase_j : base j = false := by simp [base, hj]
  let K : Finset (Vertex n) := Finset.univ.filter fun c => c i = false ∧ c j = false
  have hK_base : base ∈ K := by simp [K, hbase_i, hbase_j]
  have hK_card : K.card = 2 ^ (n - 2) := by
    let f00 : K := ⟨base, hK_base⟩
    let K01 := K.image (flip j)
    let K10 := K.image (flip i)
    let K11 := K.image (fun c => flip i (flip j c))
    have hU : K ∪ K01 ∪ K10 ∪ K11 = Finset.univ := by
      ext v
      simp only [Finset.mem_union, K, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      let c : Vertex n := fun k => if k = i ∨ k = j then false else v k
      have hc : c ∈ K := by simp [K, c]
      cases hvi : v i <;> cases hvj : v j
      · left; left; left; exact ⟨rfl, rfl⟩
      · left; left; right
        refine Finset.mem_image.mpr ⟨c, hc, ?_⟩
        ext k
        by_cases h1 : k = i
        · simp [c, flip, h1, hvi, hij]
        · by_cases h2 : k = j
          · simp [c, flip, h2, hvj]
          · simp [c, flip, h1, h2]
      · left; right
        refine Finset.mem_image.mpr ⟨c, hc, ?_⟩
        ext k
        by_cases h1 : k = i
        · simp [c, flip, h1, hvi]
        · by_cases h2 : k = j
          · simp [c, flip, h2, hvj, Ne.symm hij]
          · simp [c, flip, h1, h2]
      · right
        refine Finset.mem_image.mpr ⟨c, hc, ?_⟩
        ext k
        by_cases h1 : k = i
        · simp [c, flip, h1, hvi, hij]
        · by_cases h2 : k = j
          · simp [c, flip, h2, hvj, Ne.symm hij]
          · simp [c, flip, h1, h2]
    have hc01 : K01.card = K.card := Finset.card_image_of_injective _ (flip_inj j)
    have hc10 : K10.card = K.card := Finset.card_image_of_injective _ (flip_inj i)
    have hc11 : K11.card = K.card := Finset.card_image_of_injective _ ((flip_inj i).comp (flip_inj j))
    have hsum : (K ∪ K01 ∪ K10 ∪ K11).card ≤ K.card + K01.card + K10.card + K11.card := by
      calc (K ∪ K01 ∪ K10 ∪ K11).card
          ≤ (K ∪ K01 ∪ K10).card + K11.card := Finset.card_union_le _ _
        _ ≤ (K ∪ K01).card + K10.card + K11.card := by gcongr; exact Finset.card_union_le _ _
        _ ≤ K.card + K01.card + K10.card + K11.card := by gcongr; exact Finset.card_union_le _ _
    have h4 : 4 * K.card ≥ 2 ^ n := by
      rw [← card_vertex, ← hU]; omega
    -- Also show K embeds into (Fin n → Bool) with i,j fixed, or show pairwise disjointness
    have hd1 : Disjoint K K01 := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      simp only [K, K01, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hv1 hv2
      rcases hv2 with ⟨c, ⟨_, hcj⟩, rfl⟩
      simp [flip, hcj] at hv1
    have hd2 : Disjoint (K ∪ K01) K10 := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      simp only [Finset.mem_union, K, K01, K10, Finset.mem_filter, Finset.mem_image,
        Finset.mem_univ, true_and] at hv1 hv2
      rcases hv2 with ⟨c, ⟨hci, _⟩, rfl⟩
      rcases hv1 with ⟨hvi, _⟩ | ⟨d, ⟨hdi, _⟩, hd⟩
      · simp [flip, hci] at hvi
      · have := congrFun hd i; simp [flip, hci, hdi, hij] at this
    have hd3 : Disjoint (K ∪ K01 ∪ K10) K11 := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      simp only [Finset.mem_union, K, K01, K10, K11, Finset.mem_filter, Finset.mem_image,
        Finset.mem_univ, true_and] at hv1 hv2
      rcases hv2 with ⟨c, ⟨hci, hcj⟩, rfl⟩
      rcases hv1 with (⟨hvi, hvj⟩ | ⟨d, ⟨hdi, _⟩, hd⟩) | ⟨d, ⟨_, hdj⟩, hd⟩
      · simp [flip, hci, hij] at hvi hvj
      · have := congrFun hd i; simp [flip, hci, hdi, hij] at this
      · have := congrFun hd j; simp [flip, hcj, hdj, Ne.symm hij] at this
    have heq : (K ∪ K01 ∪ K10 ∪ K11).card = K.card + K01.card + K10.card + K11.card := by
      rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
        Finset.card_union_of_disjoint hd1]
    rw [hU, card_vertex, hc01, hc10, hc11] at heq
    have hpow : 2 ^ n = 4 * 2 ^ (n - 2) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_add]
      ring
    omega
  -- Now cover each fiber Q(c)
  let tBase : Term n := fun k => if k = i ∨ k = j then none else some (base k)
  have htBase_sub : Term.denote tBase ⊆ s := by
    intro v hv
    apply ht_sub
    simp only [Term.denote, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    intro k
    by_cases hki : k = i
    · left; subst hki; exact hi
    by_cases hkj : k = j
    · left; subst hkj; exact hj
    cases htk : t k with
    | none => left; rfl
    | some b =>
      right
      have hvk := hv k
      simp [tBase, hki, hkj, base, htk] at hvk
      exact congrArg some hvk
  let coverPair (u : Vertex n) (r : Fin n) : Finset (Term n) :=
    if u ∈ s ∧ flip r u ∈ s then {edgeTerm u r}
    else if u ∈ s then {pointTerm u}
    else if flip r u ∈ s then {pointTerm (flip r u)}
    else ∅
  have hcoverPair_card : ∀ u r, (coverPair u r).card ≤ 1 := by
    intro u r; dsimp [coverPair]; split_ifs <;> simp
  have hcoverPair_denote : ∀ u r,
      DNF.denote (coverPair u r) = s ∩ {u, flip r u} := by
    intro u r
    dsimp [coverPair, DNF.denote]
    split_ifs with h1 h2 h3
    · simp [denote_edgeTerm]
      ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl) <;> simp [h1.1, h1.2]
      · rintro ⟨_, hw⟩; exact hw
    · simp [denote_pointTerm]
      ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro rfl; simp [h2]
      · rintro ⟨hws, rfl | rfl⟩; rfl; exact absurd ⟨h2, hws⟩ h1
    · simp [denote_pointTerm]
      ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro rfl; simp [h3]
      · rintro ⟨hws, rfl | rfl⟩; exact absurd hws h2; rfl
    · simp
      ext w; simp only [Finset.notMem_empty, Finset.mem_inter, Finset.mem_insert,
        Finset.mem_singleton, false_iff, not_and]
      rintro hws (rfl | rfl)
      · exact h2 hws
      · exact h3 hws
  let d : DNF n := insert tBase ((K.erase base).biUnion fun c => coverPair c j ∪ coverPair (flip i c) j)
  refine ⟨d, ?_, ?_⟩
  · ext v
    dsimp [d, DNF.denote]
    rw [Finset.biUnion_insert, Finset.biUnion_biUnion, Finset.mem_union]
    constructor
    · rintro (hv | hv2)
      · exact htBase_sub hv
      · rcases Finset.mem_biUnion.mp hv2 with ⟨c, _, hc⟩
        have hsub : DNF.denote (coverPair c j ∪ coverPair (flip i c) j) =
            s ∩ ({c, flip j c} ∪ {flip i c, flip j (flip i c)}) := by
          dsimp [DNF.denote]
          rw [Finset.union_biUnion]
          change DNF.denote (coverPair c j) ∪ DNF.denote (coverPair (flip i c) j) = _
          rw [hcoverPair_denote, hcoverPair_denote, Finset.inter_union_distrib_left]
        have hv' : v ∈ DNF.denote (coverPair c j ∪ coverPair (flip i c) j) := hc
        rw [hsub, Finset.mem_inter] at hv'
        exact hv'.1
    · intro hvs
      let c : Vertex n := fun k => if k = i ∨ k = j then false else v k
      have hcK : c ∈ K := by simp [K, c]
      by_cases hcb : c = base
      · left
        simp only [Term.denote, tBase, Finset.mem_filter, Finset.mem_univ, true_and]
        intro k
        by_cases hk : k = i ∨ k = j
        · left; simp [hk]
        · right; simp only [hk, ↓reduceIte, Option.some.injEq]
          have hck : c k = base k := congrFun hcb k
          simp only [c, hk, ↓reduceIte] at hck
          exact hck.symm
      · right
        have hv_mem : v ∈ ({c, flip j c} : Finset (Vertex n)) ∪ {flip i c, flip j (flip i c)} := by
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          cases hvi : v i <;> cases hvj : v j
          · left; left; ext k
            by_cases h1 : k = i
            · simp [c, h1, hvi]
            · by_cases h2 : k = j
              · simp [c, h2, hvj]
              · simp [c, h1, h2]
          · left; right; ext k
            by_cases h1 : k = i
            · simp [c, flip, h1, hvi, hij]
            · by_cases h2 : k = j
              · simp [c, flip, h2, hvj]
              · simp [c, flip, h1, h2]
          · right; left; ext k
            by_cases h1 : k = i
            · simp [c, flip, h1, hvi]
            · by_cases h2 : k = j
              · simp [c, flip, h2, hvj, Ne.symm hij]
              · simp [c, flip, h1, h2]
          · right; right; ext k
            by_cases h1 : k = i
            · simp [c, flip, h1, hvi, hij]
            · by_cases h2 : k = j
              · simp [c, flip, h2, hvj, Ne.symm hij]
              · simp [c, flip, h1, h2]
        have hsub : DNF.denote (coverPair c j ∪ coverPair (flip i c) j) =
            s ∩ ({c, flip j c} ∪ {flip i c, flip j (flip i c)}) := by
          dsimp [DNF.denote]
          rw [Finset.union_biUnion]
          change DNF.denote (coverPair c j) ∪ DNF.denote (coverPair (flip i c) j) = _
          rw [hcoverPair_denote, hcoverPair_denote, Finset.inter_union_distrib_left]
        have hv' : v ∈ DNF.denote (coverPair c j ∪ coverPair (flip i c) j) := by
          rw [hsub]; exact Finset.mem_inter.mpr ⟨hvs, hv_mem⟩
        exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_erase.mpr ⟨hcb, hcK⟩, hv'⟩
  · have hle1 : d.card ≤ 1 + ((K.erase base).biUnion fun c =>
        coverPair c j ∪ coverPair (flip i c) j).card := by
      rw [add_comm 1 _]; exact Finset.card_insert_le _ _
    have hle2 : ((K.erase base).biUnion fun c =>
        coverPair c j ∪ coverPair (flip i c) j).card ≤
        ∑ c ∈ K.erase base, (coverPair c j ∪ coverPair (flip i c) j).card :=
      Finset.card_biUnion_le
    have hle3 : ∑ c ∈ K.erase base, (coverPair c j ∪ coverPair (flip i c) j).card ≤
        ∑ _c ∈ K.erase base, 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      calc (coverPair c j ∪ coverPair (flip i c) j).card
          ≤ (coverPair c j).card + (coverPair (flip i c) j).card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := add_le_add (hcoverPair_card c j) (hcoverPair_card (flip i c) j)
        _ = 2 := rfl
    have hK_erase : (K.erase base).card = 2 ^ (n - 2) - 1 := by
      rw [Finset.card_erase_of_mem hK_base, hK_card]
    have hpos2 : 1 ≤ 2 ^ (n - 2) := Nat.one_le_pow _ _ (by omega)
    have hpow2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
      have : n - 1 = n - 2 + 1 := by omega
      rw [this, pow_add, pow_one, mul_comm]
    simp only [Finset.sum_const, smul_eq_mul, hK_erase] at hle3
    omega

lemma term_eq_point_or_edge {n : ℕ} {t : Term n} (hlit : n - 1 ≤ Term.literals t) :
    (∃ v, t = pointTerm v) ∨ (∃ v i, t = edgeTerm v i) := by
  classical
  let nones := Finset.univ.filter fun i : Fin n => t i = none
  let somes := Finset.univ.filter fun i : Fin n => t i ≠ none
  have hpart : nones.card + somes.card = n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i => t i = none)
    simpa [nones, somes] using this
  change n - 1 ≤ somes.card at hlit
  have hnon : nones.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hnon with h0 | h1
  · left
    have hall : ∀ i : Fin n, ∃ b : Bool, t i = some b := by
      intro i
      cases hti : t i with
      | none =>
        have hi : i ∈ nones := by simp [nones, hti]
        rw [Finset.card_eq_zero] at h0
        simp [h0] at hi
      | some b => exact ⟨b, rfl⟩
    choose v hv using hall
    refine ⟨v, funext fun i => hv i⟩
  · right
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    have hti : t i = none := by
      have : i ∈ nones := by rw [hi]; simp
      simpa [nones] using this
    let v : Vertex n := fun k => match t k with | some b => b | none => false
    refine ⟨v, i, ?_⟩
    ext k
    by_cases hk : k = i
    · subst hk; simp [edgeTerm, hti]
    · have hk' : k ∉ nones := by rw [hi]; simp [hk]
      simp only [nones, Finset.mem_filter, Finset.mem_univ, true_and] at hk'
      cases htk : t k with
      | none => exact absurd htk hk'
      | some b => simp [edgeTerm, hk, v, htk]

lemma term_inter_parityClass_card_le_one {n : ℕ} {t : Term n} (hlit : n - 1 ≤ Term.literals t)
    (p : Bool) : (Term.denote t ∩ parityClass n p).card ≤ 1 := by
  rcases term_eq_point_or_edge hlit with ⟨v, rfl⟩ | ⟨v, i, rfl⟩
  · rw [denote_pointTerm]
    exact le_trans (Finset.card_le_card Finset.inter_subset_left) (by simp)
  · rw [denote_edgeTerm]
    by_cases hp : parity v = p
    · have hnp : parity (flip i v) ≠ p := by rw [parity_flip, hp]; cases p <;> simp
      have hsub : ({v, flip i v} ∩ parityClass n p) ⊆ {v} := by
        intro w hw
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, parityClass,
          Finset.mem_filter, Finset.mem_univ, true_and] at hw
        rcases hw with ⟨rfl | rfl, hw⟩
        · simp
        · exact absurd hw hnp
      exact le_trans (Finset.card_le_card hsub) (by simp)
    · have hsub : ({v, flip i v} ∩ parityClass n p) ⊆ {flip i v} := by
        intro w hw
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, parityClass,
          Finset.mem_filter, Finset.mem_univ, true_and] at hw
        rcases hw with ⟨rfl | rfl, hw⟩
        · exact absurd hw hp
        · simp
      exact le_trans (Finset.card_le_card hsub) (by simp)

lemma indep_large_eq_parityClass {n : ℕ} (hn : 0 < n) (I : Finset (Vertex n))
    (hindep : ∀ u ∈ I, ∀ i : Fin n, flip i u ∉ I)
    (hcard : 2 ^ (n - 1) ≤ I.card) :
    ∃ p : Bool, I = parityClass n p := by
  have hsub : ∀ i : Fin n, I ∪ I.image (flip i) = Finset.univ ∧ I.card = 2 ^ (n - 1) := by
    intro i
    have hdisj : Disjoint I (I.image (flip i)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rcases Finset.mem_image.mp hw2 with ⟨u, hu, rfl⟩
      exact hindep u hu i hw1
    have hle : (I ∪ I.image (flip i)).card ≤ 2 ^ n := by
      rw [← card_vertex]; exact Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (flip_inj i)] at hle
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_add, pow_one, mul_comm]
    have hcard_eq : I.card = 2 ^ (n - 1) := by omega
    have hfull : (I ∪ I.image (flip i)).card = (Finset.univ : Finset (Vertex n)).card := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (flip_inj i),
        card_vertex, hcard_eq, hpow]
      ring
    exact ⟨Finset.eq_univ_of_card _ hfull, hcard_eq⟩
  have hiff : ∀ i : Fin n, ∀ w : Vertex n, flip i w ∈ I ↔ w ∉ I := by
    intro i w
    constructor
    · intro hfw hw
      have := hindep w hw i
      exact this hfw
    · intro hw
      have huniv := (hsub i).1
      have hmem : flip i w ∈ I ∪ I.image (flip i) := by rw [huniv]; exact Finset.mem_univ _
      rcases Finset.mem_union.mp hmem with h | h
      · exact h
      · rcases Finset.mem_image.mp h with ⟨u, hu, huw⟩
        have : u = w := flip_inj i huw
        subst this; exact absurd hu hw
  have hne : I.Nonempty := by
    rw [← Finset.card_pos]
    have := (hsub ⟨0, hn⟩).2
    have hpos : 0 < 2 ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  obtain ⟨v0, hv0⟩ := hne
  refine ⟨parity v0, ?_⟩
  have hmain : ∀ m : ℕ, ∀ w : Vertex n,
      (Finset.univ.filter fun i : Fin n => w i ≠ v0 i).card = m →
      (w ∈ I ↔ parity w = parity v0) := by
    intro m
    induction m with
    | zero =>
      intro w hm
      have hw : w = v0 := by
        ext i
        by_contra hne
        have : i ∈ Finset.univ.filter fun j : Fin n => w j ≠ v0 j := by simp [hne]
        rw [Finset.card_eq_zero.mp hm] at this
        simp at this
      subst hw; simp [hv0]
    | succ m ih =>
      intro w hm
      have hne_diff : (Finset.univ.filter fun i : Fin n => w i ≠ v0 i).Nonempty := by
        rw [← Finset.card_pos, hm]; omega
      obtain ⟨i, hi⟩ := hne_diff
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      let w' := flip i w
      have hdiff : Finset.univ.filter (fun j : Fin n => w' j ≠ v0 j) =
          (Finset.univ.filter fun j : Fin n => w j ≠ v0 j).erase i := by
        ext j
        by_cases hj : j = i
        · subst hj
          have hwi : w' j = v0 j := by
            simp only [w', flip_apply_self]
            cases h1 : w j <;> cases h2 : v0 j <;> simp_all
          simp [hwi]
        · simp [w', flip_apply_ne hj, hj]
      have hm' : (Finset.univ.filter fun j : Fin n => w' j ≠ v0 j).card = m := by
        rw [hdiff, Finset.card_erase_of_mem (by simp [hi]), hm]; simp
      have ihw' := ih w' hm'
      have hfl : w = flip i w' := (flip_flip i w).symm
      rw [hfl, hiff i w', parity_flip]
      cases hp : parity w' <;> cases hp0 : parity v0 <;> simp_all
  ext w
  simp only [parityClass, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hmain _ w rfl

lemma no_twocube_min_k {n : ℕ} (hn : 2 ≤ n) (s : Finset (Vertex n))
    (_hno2 : ∀ t : Term n, Term.denote t ⊆ s → n - 1 ≤ Term.literals t)
    (hmink : ∀ d : DNF n, DNF.denote d = s → 2 ^ (n - 1) ≤ d.card) :
    ∃ p : Bool, parityClass n p ⊆ s := by
  classical
  let A := s ∩ parityClass n false
  let B := s ∩ parityClass n true
  let N : Vertex n → Finset (Vertex n) := fun a =>
    B.filter fun b => ∃ i : Fin n, b = flip i a
  let gaps : Finset ℕ := A.powerset.image fun X => X.card - (X.biUnion N).card
  have hgaps_ne : gaps.Nonempty := ⟨0, Finset.mem_image.mpr ⟨∅, by simp, by simp⟩⟩
  let k := gaps.max' hgaps_ne
  obtain ⟨X0, hX0_sub, hX0_eq⟩ := Finset.mem_image.mp (Finset.max'_mem gaps hgaps_ne)
  rw [Finset.mem_powerset] at hX0_sub
  have hk_ge : ∀ X ⊆ A, X.card ≤ (X.biUnion N).card + k := by
    intro X hXA
    have hmem : X.card - (X.biUnion N).card ∈ gaps :=
      Finset.mem_image.mpr ⟨X, Finset.mem_powerset.mpr hXA, rfl⟩
    have hle : X.card - (X.biUnion N).card ≤ k := Finset.le_max' gaps _ hmem
    omega
  change X0.card - (X0.biUnion N).card = k at hX0_eq
  let I : Finset (Vertex n) := if k = 0 then B else X0 ∪ (B \ X0.biUnion N)
  have hI_sub : I ⊆ s := by
    dsimp [I]; split_ifs
    · exact Finset.inter_subset_left
    · exact Finset.union_subset (hX0_sub.trans Finset.inter_subset_left)
        (Finset.sdiff_subset.trans Finset.inter_subset_left)
  have hI_indep : ∀ u ∈ I, ∀ i : Fin n, flip i u ∉ I := by
    intro u hu i hfu
    dsimp [I] at hu hfu
    split_ifs at hu hfu with hk0
    · have h1 : parity u = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
      have h2 : parity (flip i u) = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hfu).2).2
      rw [parity_flip, h1] at h2; simp at h2
    · rcases Finset.mem_union.mp hu with huX | huB <;> rcases Finset.mem_union.mp hfu with hfX | hfB
      · have h1 : parity u = false := (Finset.mem_filter.mp (Finset.mem_inter.mp (hX0_sub huX)).2).2
        have h2 : parity (flip i u) = false := (Finset.mem_filter.mp (Finset.mem_inter.mp (hX0_sub hfX)).2).2
        rw [parity_flip, h1] at h2; simp at h2
      · have hfB' : flip i u ∈ B := (Finset.mem_sdiff.mp hfB).1
        have hfnot : flip i u ∉ X0.biUnion N := (Finset.mem_sdiff.mp hfB).2
        apply hfnot
        exact Finset.mem_biUnion.mpr ⟨u, huX, Finset.mem_filter.mpr ⟨hfB', i, rfl⟩⟩
      · have huB' : u ∈ B := (Finset.mem_sdiff.mp huB).1
        have hunot : u ∉ X0.biUnion N := (Finset.mem_sdiff.mp huB).2
        apply hunot
        exact Finset.mem_biUnion.mpr ⟨flip i u, hfX, Finset.mem_filter.mpr ⟨huB', i, (flip_flip i u).symm⟩⟩
      · have h1 : parity u = true := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp huB).1).2).2
        have h2 : parity (flip i u) = true := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hfB).1).2).2
        rw [parity_flip, h1] at h2; simp at h2
  have hI_card : I.card = B.card + k := by
    dsimp [I]; split_ifs with hk0
    · omega
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hgt : (X0.biUnion N).card < X0.card := by omega
      have hdisj : Disjoint X0 (B \ X0.biUnion N) := by
        rw [Finset.disjoint_left]; intro w hwX hwB
        have hw1 : parity w = false := (Finset.mem_filter.mp (Finset.mem_inter.mp (hX0_sub hwX)).2).2
        have hw2 : parity w = true := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hwB).1).2).2
        rw [hw1] at hw2; simp at hw2
      have hNsub : X0.biUnion N ⊆ B := by
        intro w hw; rcases Finset.mem_biUnion.mp hw with ⟨a, _, ha⟩
        exact (Finset.mem_filter.mp ha).1
      have hNB : (X0.biUnion N).card ≤ B.card := Finset.card_le_card hNsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hNsub]
      omega
  -- Now apply Hall's theorem to A -> Sum B (Fin k)
  let t : {a : Vertex n // a ∈ A} → Finset (Vertex n ⊕ Fin k) := fun a =>
    (N a.1).image Sum.inl ∪ (Finset.univ : Finset (Fin k)).image Sum.inr
  have hHall : ∀ S : Finset {a : Vertex n // a ∈ A}, S.card ≤ (S.biUnion t).card := by
    intro S
    let X : Finset (Vertex n) := S.image Subtype.val
    have hXA : X ⊆ A := fun w hw => by rcases Finset.mem_image.mp hw with ⟨a, _, rfl⟩; exact a.2
    have hXcard : X.card = S.card := Finset.card_image_of_injective _ Subtype.coe_injective
    by_cases hS : S.Nonempty
    · have hsub_ne : (X.biUnion N).image Sum.inl ∪ (Finset.univ : Finset (Fin k)).image Sum.inr ⊆ S.biUnion t := by
        intro z hz
        rcases Finset.mem_union.mp hz with hz1 | hz2
        · rcases Finset.mem_image.mp hz1 with ⟨b, hb, rfl⟩
          rcases Finset.mem_biUnion.mp hb with ⟨a, haX, hab⟩
          rcases Finset.mem_image.mp haX with ⟨a', ha'S, rfl⟩
          exact Finset.mem_biUnion.mpr ⟨a', ha'S, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b, hab, rfl⟩)⟩
        · rcases Finset.mem_image.mp hz2 with ⟨j, _, rfl⟩
          obtain ⟨a', ha'S⟩ := hS
          exact Finset.mem_biUnion.mpr ⟨a', ha'S, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)⟩
      have hdisj : Disjoint ((X.biUnion N).image Sum.inl) ((Finset.univ : Finset (Fin k)).image Sum.inr) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
        simp at h
      have hcard_union : ((X.biUnion N).image Sum.inl ∪ (Finset.univ : Finset (Fin k)).image Sum.inr).card =
          (X.biUnion N).card + k := by
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective,
          Finset.card_univ, Fintype.card_fin]
      calc S.card = X.card := hXcard.symm
        _ ≤ (X.biUnion N).card + k := hk_ge X hXA
        _ = ((X.biUnion N).image Sum.inl ∪ (Finset.univ : Finset (Fin k)).image Sum.inr).card := hcard_union.symm
        _ ≤ (S.biUnion t).card := Finset.card_le_card hsub_ne
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  let AM := (Finset.univ : Finset {a : Vertex n // a ∈ A}).filter fun a => (f a).isLeft
  let AU := (Finset.univ : Finset {a : Vertex n // a ∈ A}).filter fun a => !(f a).isLeft
  have hAM_AU : AM.card + AU.card = A.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset {a : Vertex n // a ∈ A}))
      (p := fun a => (f a).isLeft)
    simpa [AM, AU, Fintype.card_coe] using h1
  have hAU_le : AU.card ≤ k := by
    have himg : AU.image f ⊆ (Finset.univ : Finset (Fin k)).image Sum.inr := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
      have hnotL : (!(f a).isLeft) = true := (Finset.mem_filter.mp ha).2
      have hfa := hf_mem a
      rcases Finset.mem_union.mp hfa with hL | hR
      · rcases Finset.mem_image.mp hL with ⟨b, _, h⟩; rw [← h] at hnotL; simp at hnotL
      · exact hR
    calc AU.card = (AU.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ ((Finset.univ : Finset (Fin k)).image Sum.inr).card := Finset.card_le_card himg
      _ = k := by rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  let matchedB : Finset (Vertex n) := B.filter fun b => ∃ a ∈ AM, f a = Sum.inl b
  have hmatchedB_sub : matchedB ⊆ B := Finset.filter_subset _ _
  have hmatchedB_card : matchedB.card = AM.card := by
    have heq : matchedB.image Sum.inl = AM.image f := by
      ext z
      simp only [Finset.mem_image, matchedB, Finset.mem_filter]
      constructor
      · rintro ⟨b, ⟨_, a, ha, hfa⟩, rfl⟩
        exact ⟨a, ha, hfa⟩
      · rintro ⟨a, ha, rfl⟩
        have hisL : (f a).isLeft = true := (Finset.mem_filter.mp ha).2
        rcases Finset.mem_union.mp (hf_mem a) with hL | hR
        · rcases Finset.mem_image.mp hL with ⟨b, hbN, hfab⟩
          exact ⟨b, ⟨(Finset.mem_filter.mp hbN).1, a, ha, hfab.symm⟩, hfab⟩
        · rcases Finset.mem_image.mp hR with ⟨j, _, h⟩; rw [← h] at hisL; simp at hisL
    rw [← Finset.card_image_of_injective matchedB (Sum.inl_injective : Function.Injective (Sum.inl : Vertex n → Vertex n ⊕ Fin k)),
      heq, Finset.card_image_of_injective AM hf_inj]
  let termOfA (a : {a : Vertex n // a ∈ A}) : Term n :=
    if h : ∃ b ∈ N a.1, f a = Sum.inl b then
      edgeTerm a.1 (Classical.choose (Finset.mem_filter.mp (Classical.choose_spec h).1).2)
    else pointTerm a.1
  have htermOfA_sub : ∀ a, Term.denote (termOfA a) ⊆ s := by
    intro a v hv
    dsimp [termOfA] at hv
    split_ifs at hv with h
    · rw [denote_edgeTerm] at hv
      have hbN := (Classical.choose_spec h).1
      have hbB := (Finset.mem_filter.mp hbN).1
      have hbi := Classical.choose_spec (Finset.mem_filter.mp hbN).2
      rcases Finset.mem_insert.mp hv with rfl | hv2
      · exact (Finset.mem_inter.mp a.2).1
      · rw [Finset.mem_singleton.mp hv2, ← hbi]
        exact (Finset.mem_inter.mp hbB).1
    · rw [denote_pointTerm, Finset.mem_singleton] at hv
      subst hv; exact (Finset.mem_inter.mp a.2).1
  have htermOfA_mem : ∀ a, a.1 ∈ Term.denote (termOfA a) := by
    intro a; dsimp [termOfA]; split_ifs
    · rw [denote_edgeTerm]; simp
    · rw [denote_pointTerm]; simp
  have htermOfA_matched : ∀ b ∈ matchedB, ∃ a, b ∈ Term.denote (termOfA a) := by
    intro b hb
    obtain ⟨hbB, a, haAM, hfa⟩ := Finset.mem_filter.mp hb
    refine ⟨a, ?_⟩
    have hex : ∃ b' ∈ N a.1, f a = Sum.inl b' := by
      rcases Finset.mem_union.mp (hf_mem a) with hL | hR
      · rcases Finset.mem_image.mp hL with ⟨b', hb'N, hfab'⟩
        exact ⟨b', hb'N, hfab'.symm⟩
      · have hisL : (f a).isLeft = true := (Finset.mem_filter.mp haAM).2
        rcases Finset.mem_image.mp hR with ⟨j, _, h⟩; rw [← h] at hisL; simp at hisL
    dsimp [termOfA]
    rw [dif_pos hex, denote_edgeTerm]
    have hb_eq : Classical.choose hex = b :=
      Sum.inl.inj ((Classical.choose_spec hex).2.symm.trans hfa)
    have hbi := Classical.choose_spec (Finset.mem_filter.mp (Classical.choose_spec hex).1).2
    exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hb_eq.symm.trans hbi))
  let d : DNF n := (Finset.univ : Finset {a : Vertex n // a ∈ A}).image termOfA ∪
    (B \ matchedB).image pointTerm
  have hd_denote : DNF.denote d = s := by
    ext v
    simp only [d, DNF.denote, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t', ⟨a, rfl⟩ | ⟨b, hb, rfl⟩, hv⟩
      · exact htermOfA_sub a hv
      · rw [denote_pointTerm, Finset.mem_singleton] at hv; subst hv
        exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hb).1).1
    · intro hvs
      by_cases hp : parity v = false
      · refine ⟨termOfA ⟨v, Finset.mem_inter.mpr ⟨hvs, by simp [parityClass, hp]⟩⟩,
          Or.inl ⟨⟨v, _⟩, rfl⟩, htermOfA_mem _⟩
      · have hpt : parity v = true := Bool.eq_true_of_not_eq_false hp
        have hvB : v ∈ B := Finset.mem_inter.mpr ⟨hvs, by simp [parityClass, hpt]⟩
        by_cases hvm : v ∈ matchedB
        · obtain ⟨a, ha⟩ := htermOfA_matched v hvm
          exact ⟨termOfA a, Or.inl ⟨a, rfl⟩, ha⟩
        · exact ⟨pointTerm v, Or.inr ⟨v, Finset.mem_sdiff.mpr ⟨hvB, hvm⟩, rfl⟩, by rw [denote_pointTerm]; simp⟩
  have hd_card : d.card ≤ I.card := by
    calc d.card ≤ ((Finset.univ : Finset {a : Vertex n // a ∈ A}).image termOfA).card +
          ((B \ matchedB).image pointTerm).card := Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset {a : Vertex n // a ∈ A}).card + (B \ matchedB).card :=
          add_le_add Finset.card_image_le Finset.card_image_le
      _ = A.card + (B.card - matchedB.card) := by
          rw [Finset.card_univ, Fintype.card_coe, Finset.card_sdiff_of_subset hmatchedB_sub]
      _ = AM.card + AU.card + (B.card - AM.card) := by rw [hAM_AU, hmatchedB_card]
      _ = B.card + AU.card := by
          have : AM.card ≤ B.card := by rw [← hmatchedB_card]; exact Finset.card_le_card hmatchedB_sub
          omega
      _ ≤ B.card + k := Nat.add_le_add_left hAU_le B.card
      _ = I.card := hI_card.symm
  have hI_ge : 2 ^ (n - 1) ≤ I.card := le_trans (hmink d hd_denote) hd_card
  obtain ⟨p, hp⟩ := indep_large_eq_parityClass (by omega) I hI_indep hI_ge
  exact ⟨p, hp ▸ hI_sub⟩

lemma two_le_pow_pred {n : ℕ} (hn : 2 ≤ n) : n ≤ 2 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm; norm_num
    · have hm2 : 2 ≤ m := by omega
      have ihm := ih hm2
      have hpos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
      have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 0 < m), pow_add, pow_one, mul_comm]
      simp only [Nat.add_sub_cancel] at hpow ⊢
      omega

lemma parityClass_sub_qualifies_unique {n : ℕ} (hn : 2 ≤ n) (s : Finset (Vertex n))
    (p : Bool) (hsub : parityClass n p ⊆ s) (hq : Qualifies n s) :
    (s ∩ parityClass n (!p)).card = 1 := by
  classical
  have hno2 : ∀ t : Term n, Term.denote t ⊆ s → n - 1 ≤ Term.literals t := by
    intro t ht
    by_contra hlt
    have hlt' : Term.literals t ≤ n - 2 := by omega
    obtain ⟨d, hd, hcard⟩ := twoCube_cover hn s t ht hlt'
    have hle := hq.1.2 ⟨d, hd, rfl⟩
    omega
  let V := s ∩ parityClass n (!p)
  have hdisj_nbrs : ∀ v1 ∈ V, ∀ v2 ∈ V, v1 ≠ v2 → ∀ i j : Fin n, flip i v1 ≠ flip j v2 := by
    intro v1 hv1 v2 hv2 hne i j heq
    by_cases hij : i = j
    · subst hij
      apply hne
      calc v1 = flip i (flip i v1) := (flip_flip i v1).symm
        _ = flip i (flip i v2) := congrArg (flip i) heq
        _ = v2 := flip_flip i v2
    · let t : Term n := fun k => if k = i ∨ k = j then none else some (v1 k)
      have ht_lit : Term.literals t ≤ n - 2 := by
        have hsub_t : (Finset.univ.filter fun k : Fin n => t k ≠ none) ⊆ (Finset.univ.erase i).erase j := by
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          have hki : k ≠ i := fun h => hk (by simp [t, h])
          have hkj : k ≠ j := fun h => hk (by simp [t, h])
          exact Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩⟩
        calc Term.literals t ≤ ((Finset.univ.erase i).erase j).card := Finset.card_le_card hsub_t
          _ = n - 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
            omega
      have ht_sub : Term.denote t ⊆ s := by
        intro w hw
        simp only [Term.denote, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hfl : ∀ k, k ≠ i → k ≠ j → w k = v1 k := by
          intro k hki hkj
          have := hw k
          simp [t, hki, hkj] at this
          exact this.symm
        have hv1_p : parity v1 = !p := (Finset.mem_filter.mp (Finset.mem_inter.mp hv1).2).2
        have hbool : ∀ a b : Bool, a ≠ b → a = !b := by decide
        by_cases hwi : w i = v1 i <;> by_cases hwj : w j = v1 j
        · have hw1 : w = v1 := by
            ext k; by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp_all
          rw [hw1]; exact (Finset.mem_inter.mp hv1).1
        · have hw1 : w = flip j v1 := by
            ext k
            by_cases h1 : k = i
            · rw [h1, flip_apply_ne hij, hwi]
            · by_cases h2 : k = j
              · rw [h2, flip_apply_self]; exact hbool _ _ (h2 ▸ hwj)
              · rw [flip_apply_ne h2]; exact hfl k h1 h2
          rw [hw1]
          apply hsub
          simp [parityClass, parity_flip, hv1_p]
        · have hw1 : w = flip i v1 := by
            ext k
            by_cases h1 : k = i
            · rw [h1, flip_apply_self]; exact hbool _ _ (h1 ▸ hwi)
            · by_cases h2 : k = j
              · rw [h2, flip_apply_ne (Ne.symm hij), hwj]
              · rw [flip_apply_ne h1]; exact hfl k h1 h2
          rw [hw1]
          apply hsub
          simp [parityClass, parity_flip, hv1_p]
        · have hw1 : w = v2 := by
            have h1 : w = flip j (flip i v1) := by
              ext k
              by_cases hk1 : k = i
              · rw [hk1, flip_apply_ne hij, flip_apply_self]; exact hbool _ _ (hk1 ▸ hwi)
              · by_cases hk2 : k = j
                · rw [hk2, flip_apply_self, flip_apply_ne (Ne.symm hij)]; exact hbool _ _ (hk2 ▸ hwj)
                · rw [flip_apply_ne hk2, flip_apply_ne hk1]; exact hfl k hk1 hk2
            rw [h1, heq, flip_flip]
          rw [hw1]; exact (Finset.mem_inter.mp hv2).1
      exact absurd (hno2 t ht_sub) (by omega)
  let Nv : Vertex n → Finset (Vertex n) := fun v => Finset.univ.image fun i : Fin n => flip i v
  have hNv_sub : ∀ v ∈ V, Nv v ⊆ parityClass n p := by
    intro v hv w hw
    rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
    have hvp : parity v = !p := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
    simp [parityClass, parity_flip, hvp]
  have hNv_card : ∀ v, (Nv v).card = n := by
    intro v
    rw [Finset.card_image_of_injective _ (fun i j h => flip_eq_flip_iff.mp h), Finset.card_univ,
      Fintype.card_fin]
  have hNv_disj : (V : Set (Vertex n)).PairwiseDisjoint Nv := by
    intro v1 hv1 v2 hv2 hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rcases Finset.mem_image.mp hw1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hw2 with ⟨j, _, heq⟩
    exact hdisj_nbrs v1 hv1 v2 hv2 hne i j heq.symm
  let U : Finset (Vertex n) := V.biUnion Nv
  have hU_sub : U ⊆ parityClass n p := Finset.biUnion_subset.mpr hNv_sub
  have hU_card : U.card = V.card * n := by
    rw [Finset.card_biUnion hNv_disj]
    simp [hNv_card]
  have hU_le : V.card * n ≤ 2 ^ (n - 1) := by
    rw [← hU_card, ← parityClass_card (by omega) p]
    exact Finset.card_le_card hU_sub
  -- Build a DNF covering s with V.card * n edges and (2^(n-1) - V.card * n) points
  let dEdges : DNF n := V.biUnion fun v => Finset.univ.image (edgeTerm v)
  let dPts : DNF n := (parityClass n p \ U).image pointTerm
  let d : DNF n := dEdges ∪ dPts
  have hd_denote : DNF.denote d = s := by
    ext w
    simp only [d, DNF.denote, Finset.mem_union, Finset.mem_biUnion,
      dEdges, dPts, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨t, ⟨v, hv, i, rfl⟩ | ⟨u, hu, rfl⟩, hw⟩
      · rw [denote_edgeTerm] at hw
        rcases Finset.mem_insert.mp hw with rfl | hw2
        · exact (Finset.mem_inter.mp hv).1
        · rw [Finset.mem_singleton.mp hw2]
          exact hsub (hNv_sub v hv (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
      · rw [denote_pointTerm, Finset.mem_singleton] at hw; subst hw
        exact hsub hu.1
    · intro hws
      by_cases hp : parity w = p
      · have hwP : w ∈ parityClass n p := by simp [parityClass, hp]
        by_cases hwU : w ∈ U
        · rcases Finset.mem_biUnion.mp hwU with ⟨v, hv, hwi⟩
          rcases Finset.mem_image.mp hwi with ⟨i, _, rfl⟩
          refine ⟨edgeTerm v i, Or.inl ⟨v, hv, i, rfl⟩, ?_⟩
          rw [denote_edgeTerm]; simp
        · refine ⟨pointTerm w, Or.inr ⟨w, ⟨hwP, hwU⟩, rfl⟩, ?_⟩
          rw [denote_pointTerm]; simp
      · have hwnp : parity w = !p := by cases hpw : parity w <;> cases p <;> simp_all
        have hwV : w ∈ V := Finset.mem_inter.mpr ⟨hws, by simp [parityClass, hwnp]⟩
        refine ⟨edgeTerm w ⟨0, by omega⟩, Or.inl ⟨w, hwV, ⟨0, by omega⟩, rfl⟩, ?_⟩
        rw [denote_edgeTerm]; simp
  have hd_lit : DNF.literals d ≤ n * 2 ^ (n - 1) - V.card * n := by
    have h1 : DNF.literals dEdges ≤ V.card * n * (n - 1) := by
      calc DNF.literals dEdges = ∑ t ∈ dEdges, Term.literals t := rfl
        _ ≤ ∑ _t ∈ dEdges, (n - 1) := by
          refine Finset.sum_le_sum fun t ht => ?_
          rcases Finset.mem_biUnion.mp ht with ⟨v, _, ht'⟩
          rcases Finset.mem_image.mp ht' with ⟨i, _, rfl⟩
          rw [literals_edgeTerm]
        _ = dEdges.card * (n - 1) := by simp
        _ ≤ (∑ _v ∈ V, (Finset.univ.image (edgeTerm _v)).card) * (n - 1) := by
          gcongr; exact Finset.card_biUnion_le
        _ ≤ (∑ _v ∈ V, n) * (n - 1) := by
          gcongr with v _
          exact le_trans Finset.card_image_le (by simp)
        _ = V.card * n * (n - 1) := by simp
    have h2 : DNF.literals dPts ≤ (2 ^ (n - 1) - V.card * n) * n := by
      calc DNF.literals dPts = ∑ t ∈ dPts, Term.literals t := rfl
        _ ≤ ∑ _t ∈ dPts, n := by
          refine Finset.sum_le_sum fun t ht => ?_
          rcases Finset.mem_image.mp ht with ⟨u, _, rfl⟩
          rw [literals_pointTerm]
        _ = dPts.card * n := by simp
        _ ≤ (parityClass n p \ U).card * n := by gcongr; exact Finset.card_image_le
        _ = (2 ^ (n - 1) - V.card * n) * n := by
          rw [Finset.card_sdiff_of_subset hU_sub, parityClass_card (by omega) p, hU_card]
    have hsum : DNF.literals d ≤ DNF.literals dEdges + DNF.literals dPts := by
      dsimp [DNF.literals, d]
      have hs : (dEdges ∪ dPts) \ dEdges ⊆ dPts := fun x hx => by
        rcases Finset.mem_sdiff.mp hx with ⟨h1, h2⟩
        exact (Finset.mem_union.mp h1).resolve_left h2
      calc ∑ t ∈ dEdges ∪ dPts, Term.literals t
          = ∑ t ∈ (dEdges ∪ dPts) \ dEdges, Term.literals t + ∑ t ∈ dEdges, Term.literals t :=
            (Finset.sum_sdiff Finset.subset_union_left).symm
        _ ≤ ∑ t ∈ dPts, Term.literals t + ∑ t ∈ dEdges, Term.literals t :=
            Nat.add_le_add_right (Finset.sum_le_sum_of_subset hs) _
        _ = ∑ t ∈ dEdges, Term.literals t + ∑ t ∈ dPts, Term.literals t := add_comm _ _
    have hcalc : V.card * n * (n - 1) + (2 ^ (n - 1) - V.card * n) * n =
        n * 2 ^ (n - 1) - V.card * n := by
      have hmn : V.card * n ≤ n * 2 ^ (n - 1) :=
        le_trans hU_le (Nat.le_mul_of_pos_left _ (by omega))
      rw [← Nat.cast_inj (R := ℤ)]
      push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hU_le, Nat.cast_sub hmn]
      ring
    omega
  have hmin_lit := hq.2.2 ⟨d, hd_denote, rfl⟩
  have hV_le1 : V.card ≤ 1 := by
    by_contra hgt
    have hge2 : 2 ≤ V.card := by omega
    have hlt : n * 2 ^ (n - 1) - V.card * n < n * (2 ^ (n - 1) - 1) := by
      have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
      have hmn : V.card * n ≤ n * 2 ^ (n - 1) :=
        le_trans hU_le (Nat.le_mul_of_pos_left _ (by omega))
      zify [Nat.cast_sub hpos, Nat.cast_sub hmn]
      nlinarith
    omega
  have hV_ne0 : V.card ≠ 0 := by
    intro h0
    have hV_empty : V = ∅ := Finset.card_eq_zero.mp h0
    have hs_eq : s = parityClass n p := by
      ext w
      constructor
      · intro hws
        by_contra hnp
        have hwnp : parity w = !p := by
          simp only [parityClass, Finset.mem_filter, Finset.mem_univ, true_and] at hnp
          cases hpw : parity w <;> cases p <;> simp_all
        have : w ∈ V := Finset.mem_inter.mpr ⟨hws, by simp [parityClass, hwnp]⟩
        simp [hV_empty] at this
      · exact fun hw => hsub hw
    obtain ⟨d0, hd0_denote, hd0_lit⟩ := hq.2.1
    have hd0_card : 2 ^ (n - 1) ≤ d0.card := hq.1.2 ⟨d0, hd0_denote, rfl⟩
    have hd0_pts : ∀ t ∈ d0, Term.literals t = n := by
      intro t ht
      have hsub_t : Term.denote t ⊆ parityClass n p := by
        rw [← hs_eq, ← hd0_denote]; exact Finset.subset_biUnion_of_mem _ ht
      have hge : n - 1 ≤ Term.literals t := hno2 t (hs_eq ▸ hsub_t)
      rcases term_eq_point_or_edge hge with ⟨v, rfl⟩ | ⟨v, i, rfl⟩
      · exact literals_pointTerm v
      · exfalso
        have h1 : flip i v ∈ Term.denote (edgeTerm v i) := by rw [denote_edgeTerm]; simp
        have h2 : v ∈ Term.denote (edgeTerm v i) := by rw [denote_edgeTerm]; simp
        have hp1 := (Finset.mem_filter.mp (hsub_t h1)).2
        have hp2 := (Finset.mem_filter.mp (hsub_t h2)).2
        rw [parity_flip, hp2] at hp1
        cases p <;> simp at hp1
    have hlit_ge : n * 2 ^ (n - 1) ≤ DNF.literals d0 := by
      calc n * 2 ^ (n - 1) ≤ n * d0.card := Nat.mul_le_mul_left n hd0_card
        _ = ∑ _t ∈ d0, n := by simp [mul_comm]
        _ = ∑ t ∈ d0, Term.literals t := Finset.sum_congr rfl fun t ht => (hd0_pts t ht).symm
        _ = DNF.literals d0 := rfl
    have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
    have hnle : n ≤ n * 2 ^ (n - 1) := Nat.le_mul_of_pos_right n hpos
    rw [hd0_lit, Nat.mul_sub_left_distrib, mul_one] at hlit_ge
    omega
  exact Nat.le_antisymm hV_le1 (Nat.pos_of_ne_zero hV_ne0)

lemma qualifies_of_parityClass_union {n : ℕ} (hn : 2 ≤ n) (v : Vertex n) :
    Qualifies n (parityClass n (!(parity v)) ∪ {v}) := by
  classical
  let p := !(parity v)
  let s := parityClass n p ∪ {v}
  have hvp : parity v = !p := by simp [p]
  have hs_inter : s ∩ parityClass n (!p) = {v} := by
    ext w
    simp only [s, Finset.mem_inter, Finset.mem_union, Finset.mem_singleton, parityClass,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hpw | rfl, hnp⟩
      · rw [hpw] at hnp; cases p <;> simp at hnp
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, hvp⟩
  have hno2 : ∀ t : Term n, Term.denote t ⊆ s → n - 1 ≤ Term.literals t := by
    intro t ht
    by_contra hlt
    have hlt' : Term.literals t ≤ n - 2 := by omega
    let nones := Finset.univ.filter fun i : Fin n => t i = none
    let somes := Finset.univ.filter fun i : Fin n => t i ≠ none
    have hpart : nones.card + somes.card = n := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i => t i = none)
      simpa [nones, somes] using this
    change somes.card ≤ n - 2 at hlt'
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < nones.card)
    simp only [nones, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    let base : Vertex n := fun k => match t k with | some b => b | none => false
    have hbase_mem : base ∈ Term.denote t := by
      simp only [Term.denote, Finset.mem_filter, Finset.mem_univ, true_and]
      intro k; cases htk : t k with | none => left; rfl | some b => right; simp [base, htk]
    have hfi : flip i base ∈ Term.denote t := by
      simp only [Term.denote, Finset.mem_filter, Finset.mem_univ, true_and]
      intro k; by_cases hk : k = i
      · subst hk; left; exact hi
      · rw [flip_apply_ne hk]; cases htk : t k with | none => left; rfl | some b => right; simp [base, htk]
    have hfj : flip j base ∈ Term.denote t := by
      simp only [Term.denote, Finset.mem_filter, Finset.mem_univ, true_and]
      intro k; by_cases hk : k = j
      · subst hk; left; exact hj
      · rw [flip_apply_ne hk]; cases htk : t k with | none => left; rfl | some b => right; simp [base, htk]
    have hfij : flip i (flip j base) ∈ Term.denote t := by
      simp only [Term.denote, Finset.mem_filter, Finset.mem_univ, true_and]
      intro k; by_cases hk1 : k = i
      · subst hk1; left; exact hi
      · by_cases hk2 : k = j
        · subst hk2; left; exact hj
        · rw [flip_apply_ne hk1, flip_apply_ne hk2]; cases htk : t k with | none => left; rfl | some b => right; simp [base, htk]
    have hfij_ne : flip i (flip j base) ≠ base := by
      intro h
      have := congrFun h i
      rw [flip_apply_self, flip_apply_ne hij] at this
      cases hbi : base i <;> simp_all
    have hfi_ne : flip i base ≠ flip j base := fun h => hij (flip_eq_flip_iff.mp h)
    by_cases hbp : parity base = !p
    · have h1 : base ∈ s ∩ parityClass n (!p) := Finset.mem_inter.mpr ⟨ht hbase_mem, by simp [parityClass, hbp]⟩
      have h2 : flip i (flip j base) ∈ s ∩ parityClass n (!p) :=
        Finset.mem_inter.mpr ⟨ht hfij, by simp [parityClass, parity_flip, hbp]⟩
      rw [hs_inter, Finset.mem_singleton] at h1 h2
      exact hfij_ne (h2.trans h1.symm)
    · have hbp' : parity base = p := by
        cases h1 : parity base <;> cases h2 : parity v <;> simp_all [p]
      have h1 : flip i base ∈ s ∩ parityClass n (!p) :=
        Finset.mem_inter.mpr ⟨ht hfi, by simp [parityClass, parity_flip, hbp']⟩
      have h2 : flip j base ∈ s ∩ parityClass n (!p) :=
        Finset.mem_inter.mpr ⟨ht hfj, by simp [parityClass, parity_flip, hbp']⟩
      rw [hs_inter, Finset.mem_singleton] at h1 h2
      exact hfi_ne (h1.trans h2.symm)
  -- Witness DNF
  let Nv : Finset (Vertex n) := Finset.univ.image fun i : Fin n => flip i v
  have hNv_sub : Nv ⊆ parityClass n p := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
    simp [parityClass, parity_flip, hvp]
  have hNv_card : Nv.card = n := by
    rw [Finset.card_image_of_injective _ (fun i j h => flip_eq_flip_iff.mp h), Finset.card_univ,
      Fintype.card_fin]
  let dEdges : DNF n := Finset.univ.image (edgeTerm v)
  let dPts : DNF n := (parityClass n p \ Nv).image pointTerm
  let d : DNF n := dEdges ∪ dPts
  have hd_disj : Disjoint dEdges dPts := by
    rw [Finset.disjoint_left]; intro t ht1 ht2
    rcases Finset.mem_image.mp ht1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp ht2 with ⟨u, _, heq⟩
    have h1 := literals_edgeTerm v i
    have h2 := literals_pointTerm u
    rw [← heq, h2] at h1; omega
  have hdEdges_card : dEdges.card = n := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      by_contra hne
      have h1 : edgeTerm v i i = none := by simp [edgeTerm]
      have h2 : edgeTerm v j i = some (v i) := by simp [edgeTerm, hne]
      rw [hij] at h1; rw [h1] at h2; simp at h2
  have hdPts_card : dPts.card = 2 ^ (n - 1) - n := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_sdiff_of_subset hNv_sub, parityClass_card (by omega) p, hNv_card]
    · intro u1 u2 hu
      ext i; exact Option.some.inj (congrFun hu i)
  have hd_denote : DNF.denote d = s := by
    ext w
    simp only [d, DNF.denote, Finset.mem_union, Finset.mem_biUnion,
      dEdges, dPts, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨t, ⟨i, rfl⟩ | ⟨u, hu, rfl⟩, hw⟩
      · rw [denote_edgeTerm] at hw
        rcases Finset.mem_insert.mp hw with rfl | hw2
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        · rw [Finset.mem_singleton.mp hw2]
          exact Finset.mem_union_left _ (hNv_sub (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
      · rw [denote_pointTerm, Finset.mem_singleton] at hw; subst hw
        exact Finset.mem_union_left _ hu.1
    · intro hws
      rcases Finset.mem_union.mp hws with hwP | hwv
      · by_cases hwN : w ∈ Nv
        · rcases Finset.mem_image.mp hwN with ⟨i, _, rfl⟩
          refine ⟨edgeTerm v i, Or.inl ⟨i, rfl⟩, ?_⟩; rw [denote_edgeTerm]; simp
        · refine ⟨pointTerm w, Or.inr ⟨w, ⟨hwP, hwN⟩, rfl⟩, ?_⟩; rw [denote_pointTerm]; simp
      · rw [Finset.mem_singleton.mp hwv]
        refine ⟨edgeTerm v ⟨0, by omega⟩, Or.inl ⟨⟨0, by omega⟩, rfl⟩, ?_⟩
        rw [denote_edgeTerm]; simp
  have hd_card : d.card = 2 ^ (n - 1) := by
    rw [Finset.card_union_of_disjoint hd_disj, hdEdges_card, hdPts_card]
    have := two_le_pow_pred hn
    omega
  have hd_lit : DNF.literals d = n * (2 ^ (n - 1) - 1) := by
    dsimp [DNF.literals, d]
    rw [Finset.sum_union hd_disj]
    have s1 : ∑ t ∈ dEdges, Term.literals t = n * (n - 1) := by
      have : ∀ t ∈ dEdges, Term.literals t = n - 1 := by
        intro t ht; rcases Finset.mem_image.mp ht with ⟨i, _, rfl⟩; exact literals_edgeTerm v i
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, hdEdges_card]
    have s2 : ∑ t ∈ dPts, Term.literals t = (2 ^ (n - 1) - n) * n := by
      have : ∀ t ∈ dPts, Term.literals t = n := by
        intro t ht; rcases Finset.mem_image.mp ht with ⟨u, _, rfl⟩; exact literals_pointTerm u
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, hdPts_card]
    rw [s1, s2]
    have h2 : n ≤ 2 ^ (n - 1) := two_le_pow_pred hn
    have h1pow : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
    rw [← Nat.cast_inj (R := ℤ)]
    push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub h2, Nat.cast_sub h1pow]
    ring
  refine ⟨⟨⟨d, hd_denote, hd_card⟩, ?_⟩, ⟨⟨d, hd_denote, hd_lit⟩, ?_⟩⟩
  · rintro k ⟨d', hd', rfl⟩
    have hd'' : d'.biUnion Term.denote = s := hd'
    have hsubP : parityClass n p ⊆ d'.biUnion Term.denote := by
      rw [hd'']; exact Finset.subset_union_left
    calc 2 ^ (n - 1) = (parityClass n p).card := (parityClass_card (by omega) p).symm
      _ ≤ (d'.biUnion fun t => Term.denote t ∩ parityClass n p).card := by
        refine Finset.card_le_card fun w hw => ?_
        rcases Finset.mem_biUnion.mp (hsubP hw) with ⟨t, ht, hwt⟩
        exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_inter.mpr ⟨hwt, hw⟩⟩
      _ ≤ ∑ t ∈ d', (Term.denote t ∩ parityClass n p).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ d', 1 := by
        refine Finset.sum_le_sum fun t ht => term_inter_parityClass_card_le_one ?_ p
        apply hno2 t
        rw [← hd'']
        exact Finset.subset_biUnion_of_mem _ ht
      _ = d'.card := by simp
  · rintro k ⟨d', hd', rfl⟩
    have hd'' : d'.biUnion Term.denote = s := hd'
    have hlit_all : ∀ t ∈ d', n - 1 ≤ Term.literals t := fun t ht =>
      hno2 t (hd'' ▸ Finset.subset_biUnion_of_mem _ ht)
    let d1 := d'.filter fun t => Term.literals t = n - 1
    let d0 := d'.filter fun t => Term.literals t ≠ n - 1
    have hd'_part : d1.card + d0.card = d'.card := by
      simpa [d1, d0] using Finset.card_filter_add_card_filter_not (s := d') (p := fun t => Term.literals t = n - 1)
    have hd1_disj : Disjoint d1 d0 :=
      Finset.disjoint_left.mpr fun t h1 h0 => (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
    have hd1_union : d1 ∪ d0 = d' := by
      ext t; simp only [Finset.mem_union, d1, d0, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hl : Term.literals t = n - 1
        · exact Or.inl ⟨h, hl⟩
        · exact Or.inr ⟨h, hl⟩
    have hd0_ge : ∀ t ∈ d0, Term.literals t = n := by
      intro t ht
      have hne := (Finset.mem_filter.mp ht).2
      have hge := hlit_all t (Finset.mem_filter.mp ht).1
      have hle : Term.literals t ≤ n := by
        calc Term.literals t = (Finset.univ.filter fun i : Fin n => t i ≠ none).card := rfl
          _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
          _ = n := Finset.card_fin n
      omega
    let C1 := d1.biUnion fun t => Term.denote t ∩ parityClass n p
    have hC1_sub : C1 ⊆ Nv := by
      intro w hw
      rcases Finset.mem_biUnion.mp hw with ⟨t, ht1, hw'⟩
      have ht := (Finset.mem_filter.mp ht1).1
      have ht_lit := (Finset.mem_filter.mp ht1).2
      have hsub_s : Term.denote t ⊆ s := hd'' ▸ Finset.subset_biUnion_of_mem _ ht
      rcases term_eq_point_or_edge (by omega : n - 1 ≤ Term.literals t) with ⟨u, rfl⟩ | ⟨u, i, rfl⟩
      · rw [literals_pointTerm] at ht_lit; omega
      · rw [denote_edgeTerm] at hw' hsub_s
        have hwP := (Finset.mem_inter.mp hw').2
        have hwu := (Finset.mem_inter.mp hw').1
        have hp_u : u ∈ s := hsub_s (by simp)
        have hp_fu : flip i u ∈ s := hsub_s (by simp)
        rcases Finset.mem_insert.mp hwu with rfl | hwu2
        · have hup : parity w = p := (Finset.mem_filter.mp hwP).2
          have hfup : parity (flip i w) = !p := by rw [parity_flip, hup]
          have hmem : flip i w ∈ s ∩ parityClass n (!p) :=
            Finset.mem_inter.mpr ⟨hp_fu, by simp [parityClass, hfup]⟩
          rw [hs_inter, Finset.mem_singleton] at hmem
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [← hmem, flip_flip]⟩
        · rw [Finset.mem_singleton.mp hwu2] at hwP ⊢
          have hup : parity u = !p := by
            have h' := (Finset.mem_filter.mp hwP).2
            rw [parity_flip] at h'
            simpa using congrArg Bool.not h'
          have hmem : u ∈ s ∩ parityClass n (!p) :=
            Finset.mem_inter.mpr ⟨hp_u, by simp [parityClass, hup]⟩
          rw [hs_inter, Finset.mem_singleton] at hmem
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [hmem]⟩
    have hC1_le_n : C1.card ≤ n :=
      le_trans (Finset.card_le_card hC1_sub) hNv_card.le
    have hC1_le_d1 : C1.card ≤ d1.card := by
      calc C1.card ≤ ∑ t ∈ d1, (Term.denote t ∩ parityClass n p).card := Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ d1, 1 := Finset.sum_le_sum fun t ht =>
            term_inter_parityClass_card_le_one (hlit_all t (Finset.mem_filter.mp ht).1) p
        _ = d1.card := by simp
    have hrem_sub : parityClass n p \ C1 ⊆ d0.biUnion fun t => Term.denote t ∩ parityClass n p := by
      intro w hw
      obtain ⟨hwP, hwC1⟩ := Finset.mem_sdiff.mp hw
      have hws : w ∈ DNF.denote d' := by rw [hd']; exact Finset.mem_union_left _ hwP
      rcases Finset.mem_biUnion.mp hws with ⟨t, ht, hwt⟩
      have ht0 : t ∈ d0 := by
        refine Finset.mem_filter.mpr ⟨ht, fun heq => hwC1 ?_⟩
        exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, heq⟩, Finset.mem_inter.mpr ⟨hwt, hwP⟩⟩
      exact Finset.mem_biUnion.mpr ⟨t, ht0, Finset.mem_inter.mpr ⟨hwt, hwP⟩⟩
    have hd0_card : 2 ^ (n - 1) - C1.card ≤ d0.card := by
      have hC1_subP : C1 ⊆ parityClass n p := hC1_sub.trans hNv_sub
      calc 2 ^ (n - 1) - C1.card
          = (parityClass n p \ C1).card := by rw [Finset.card_sdiff_of_subset hC1_subP, parityClass_card (by omega) p]
        _ ≤ (d0.biUnion fun t => Term.denote t ∩ parityClass n p).card := Finset.card_le_card hrem_sub
        _ ≤ ∑ t ∈ d0, (Term.denote t ∩ parityClass n p).card := Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ d0, 1 := Finset.sum_le_sum fun t ht =>
            term_inter_parityClass_card_le_one (hlit_all t (Finset.mem_filter.mp ht).1) p
        _ = d0.card := by simp
    have hlit_sum : DNF.literals d' = d1.card * (n - 1) + d0.card * n := by
      dsimp [DNF.literals]
      rw [← hd1_union, Finset.sum_union hd1_disj]
      have s1 : ∑ t ∈ d1, Term.literals t = d1.card * (n - 1) := by
        rw [Finset.sum_congr rfl fun t ht => (Finset.mem_filter.mp ht).2, Finset.sum_const, smul_eq_mul]
      have s0 : ∑ t ∈ d0, Term.literals t = d0.card * n := by
        rw [Finset.sum_congr rfl fun t ht => hd0_ge t ht, Finset.sum_const, smul_eq_mul]
      rw [s1, s0]
    rw [hlit_sum]
    have h2n : n ≤ 2 ^ (n - 1) := two_le_pow_pred hn
    zify [hn, h2n, hC1_le_n]
    have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have hsub_n : ((2 ^ (n - 1) - 1 : ℕ) : ℤ) = (2 ^ (n - 1) : ℤ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; norm_num
    have hd0_z : (2 ^ (n - 1) : ℤ) - (C1.card : ℤ) ≤ (d0.card : ℤ) := by
      have : C1.card ≤ 2 ^ (n - 1) := le_trans hC1_le_n h2n
      omega
    have hd1_z : (C1.card : ℤ) ≤ (d1.card : ℤ) := by exact_mod_cast hC1_le_d1
    have hc1_z : (C1.card : ℤ) ≤ (n : ℤ) := by exact_mod_cast hC1_le_n
    rw [hn1, hsub_n]
    nlinarith

end OMA.P_mo_232311

theorem OMA.solution : type_of% @OMA.S_mo_232311.main := by
  intro n hn
  open OMA.S_mo_232311 OMA.P_mo_232311 in
  by_cases hn1 : n = 1
  · subst hn1
    simp only [↓reduceIte]
    have huniq : Qualifies 1 (Finset.univ : Finset (Vertex 1)) := by
      let d0 : DNF 1 := {fun _ => none}
      have hd0_den : DNF.denote d0 = Finset.univ := by
        ext v; simp [d0, DNF.denote, Term.denote]
      have hd0_card : d0.card = 1 := by simp [d0]
      have hd0_lit : DNF.literals d0 = 0 := by simp [d0, DNF.literals, Term.literals]
      refine ⟨⟨⟨d0, hd0_den, hd0_card⟩, ?_⟩, ⟨⟨d0, hd0_den, hd0_lit⟩, ?_⟩⟩
      · rintro k ⟨d, hd, hdk⟩
        by_contra hlt
        have h0 : d = ∅ := Finset.card_eq_zero.mp (by omega)
        subst h0
        simp [DNF.denote] at hd
        have : (fun _ : Fin 1 => false) ∈ (Finset.univ : Finset (Vertex 1)) := Finset.mem_univ _
        rw [← hd] at this; simp at this
      · rintro k ⟨d, hd, hdk⟩; omega
    have heq_univ : ∀ s : Finset (Vertex 1), Qualifies 1 s → s = Finset.univ := by
      intro s hq
      obtain ⟨d, hd, hdlit⟩ := hq.2.1
      have hd_ne : d.Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        have hle := hq.1.2 ⟨∅, hd, rfl⟩
        simp at hle
      obtain ⟨t, ht⟩ := hd_ne
      have htl : Term.literals t = 0 := by
        have := Finset.single_le_sum (f := Term.literals) (fun _ _ => Nat.zero_le _) ht
        change Term.literals t ≤ DNF.literals d at this
        omega
      have ht_all : ∀ i : Fin 1, t i = none := by
        intro i; by_contra hni
        have : i ∈ Finset.univ.filter fun j : Fin 1 => t j ≠ none :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni⟩
        have := Finset.card_pos.mpr ⟨i, this⟩
        change 0 < Term.literals t at this
        omega
      have ht_den : Term.denote t = Finset.univ := by
        ext v; simp [Term.denote, ht_all]
      rw [← hd, Finset.eq_univ_iff_forall]
      intro v; exact Finset.mem_biUnion.mpr ⟨t, ht, by rw [ht_den]; exact Finset.mem_univ _⟩
    have e : {s : Finset (Vertex 1) // Qualifies 1 s} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨Finset.univ, huniq⟩
        left_inv := fun ⟨s, hs⟩ => Subtype.ext (heq_univ s hs).symm
        right_inv := fun () => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_unit]
  · have hn2 : 2 ≤ n := by omega
    simp only [hn1, ↓reduceIte]
    let toQ : Vertex n → {s : Finset (Vertex n) // Qualifies n s} := fun v =>
      ⟨parityClass n (!(parity v)) ∪ {v}, qualifies_of_parityClass_union hn2 v⟩
    have htoQ_inj : Function.Injective toQ := by
      intro v1 v2 heq
      have hs : parityClass n (!(parity v1)) ∪ {v1} = parityClass n (!(parity v2)) ∪ {v2} :=
        congrArg Subtype.val heq
      have hcard1 : (parityClass n (!(parity v1))).card = 2 ^ (n - 1) := parityClass_card (by omega) _
      have h2ge2 : 2 ≤ 2 ^ (n - 1) := le_trans hn2 (two_le_pow_pred hn2)
      have hpar : parity v1 = parity v2 := by
        by_contra hne
        have hp_eq : (!parity v1) = parity v2 := by
          cases h1 : parity v1 <;> cases h2 : parity v2 <;> simp_all
        have hsub : parityClass n (!(parity v1)) ⊆ parityClass n (!(parity v2)) ∪ {v2} := by
          rw [← hs]; exact Finset.subset_union_left
        have hsub' : parityClass n (parity v2) ⊆ {v2} := by
          intro w hw
          have hw' := hsub (by simpa [hp_eq] using hw)
          rcases Finset.mem_union.mp hw' with hwP | hwv
          · exfalso
            have hw1 : parity w = parity v2 := (Finset.mem_filter.mp hw).2
            have hw2 : parity w = !(parity v2) := (Finset.mem_filter.mp hwP).2
            rw [hw1] at hw2; cases parity v2 <;> simp at hw2
          · exact hwv
        have hc := Finset.card_le_card hsub'
        rw [parityClass_card (by omega) _, Finset.card_singleton] at hc
        omega
      have hinter1 : (parityClass n (!(parity v1)) ∪ {v1}) ∩ parityClass n (parity v1) = {v1} := by
        ext w
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton, parityClass,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hw | rfl, hpw⟩
          · rw [hw] at hpw; cases parity v1 <;> simp at hpw
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, rfl⟩
      have hinter2 : (parityClass n (!(parity v2)) ∪ {v2}) ∩ parityClass n (parity v1) = {v2} := by
        rw [hpar]
        ext w
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton, parityClass,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hw | rfl, hpw⟩
          · rw [hw] at hpw; cases parity v2 <;> simp at hpw
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, rfl⟩
      have hsing : ({v1} : Finset (Vertex n)) = {v2} := by
        rw [← hinter1, hs, hinter2]
      exact Finset.singleton_injective hsing
    have htoQ_surj : Function.Surjective toQ := by
      rintro ⟨s, hq⟩
      have hno2 : ∀ t : Term n, Term.denote t ⊆ s → n - 1 ≤ Term.literals t := by
        intro t ht
        by_contra hlt
        obtain ⟨d, hd, hcard⟩ := twoCube_cover hn2 s t ht (by omega)
        have hle := hq.1.2 ⟨d, hd, rfl⟩
        omega
      have hmink : ∀ d : DNF n, DNF.denote d = s → 2 ^ (n - 1) ≤ d.card :=
        fun d hd => hq.1.2 ⟨d, hd, rfl⟩
      obtain ⟨p, hp⟩ := no_twocube_min_k hn2 s hno2 hmink
      have hc1 := parityClass_sub_qualifies_unique hn2 s p hp hq
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc1
      have hvs : v ∈ s ∩ parityClass n (!p) := by rw [hv]; simp
      have hvp : parity v = !p := (Finset.mem_filter.mp (Finset.mem_inter.mp hvs).2).2
      have hnp : (!parity v) = p := by rw [hvp, Bool.not_not]
      refine ⟨v, Subtype.ext ?_⟩
      ext w
      constructor
      · intro hw
        rcases Finset.mem_union.mp hw with hwP | hwv
        · exact hp (by simpa [hnp] using hwP)
        · rw [Finset.mem_singleton.mp hwv]; exact (Finset.mem_inter.mp hvs).1
      · intro hws
        by_cases hwp : parity w = p
        · exact Finset.mem_union_left _ (by simp [parityClass, hnp, hwp])
        · have hwnp : parity w = !p := by cases hw' : parity w <;> cases p <;> simp_all
          have hw_inter : w ∈ s ∩ parityClass n (!p) := Finset.mem_inter.mpr ⟨hws, by simp [parityClass, hwnp]⟩
          rw [hv, Finset.mem_singleton] at hw_inter
          exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hw_inter)
    have e : Vertex n ≃ {s : Finset (Vertex n) // Qualifies n s} :=
      Equiv.ofBijective toQ ⟨htoQ_inj, htoQ_surj⟩
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]

