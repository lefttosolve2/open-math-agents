import OMAStatements.S_mo_412727
import Mathlib

/-!
# A weight-preserving bijection on permutations

We prove that for every `n`, the number of canonical permutations of `Fin n` with `k` odd
ascents equals the number of canonical odd-cycle permutations with `k` cycles whose cycles
are 2-coloured with the first cycle's colour fixed.

On the permutation side, grouping canonical cycle decompositions by their underlying word
`w` (necessarily beginning with `0`) shows that the cycle heads are subsets of the
right-to-left minima of `w.tail`, giving weight `2 ^ rlMinCount w.tail`. A first-block
decomposition around `0` reduces the weighted count `P m k` to a two-step recurrence.
On the coloured odd-cycle side, freeing the first cycle's colour doubles the count to
`R n k`, and decomposing at the first cycle (whose length is odd) gives the matching
two-step recurrence. Equality of fiber cardinalities yields the required bijection.
-/

namespace OMA.P_mo_412727

open OMA.S_mo_412727

section BasicDefs

abbrev PermWords (n : ℕ) := {w : List (Fin n) // w.Perm (List.finRange n)}

def rlMinCount {n : ℕ} : List (Fin n) → ℕ
  | [] => 0
  | x :: xs => (if xs.all (fun y => decide (x < y)) then 1 else 0) + rlMinCount xs

abbrev OddColouredAll (n : ℕ) := {cs : List (S_mo_412727.Cycle n × Bool) //
  canonical (cs.map Prod.fst) ∧ ∀ c ∈ cs, Odd (1 + c.1.2.length)}

noncomputable instance instFintypePermWords (n : ℕ) : Fintype (PermWords n) := by
  haveI : Finite (PermWords n) := by
    have hinj : Function.Injective (fun w : PermWords n =>
        fun i : Fin n => w.val[i.val]'(by rw [w.prop.length_eq, List.length_finRange]; exact i.isLt)) := by
      intro w₁ w₂ h
      apply Subtype.ext
      apply List.ext_getElem
      · rw [w₁.prop.length_eq, w₂.prop.length_eq]
      · intro i hi₁ hi₂
        exact congrFun h ⟨i, by rw [w₁.prop.length_eq, List.length_finRange] at hi₁; exact hi₁⟩
    exact Finite.of_injective _ hinj
  exact Fintype.ofFinite _

lemma word_eq_nil_iff {n : ℕ} (cs : List (S_mo_412727.Cycle n)) : word cs = [] ↔ cs = [] := by
  cases cs with
  | nil => simp [word]
  | cons c cs' => simp [word]

lemma word_cons_eq {n : ℕ} (c : S_mo_412727.Cycle n) (cs : List (S_mo_412727.Cycle n)) :
    word (c :: cs) = c.1 :: (c.2 ++ word cs) := by
  simp [word]

lemma length_le_word_length {n : ℕ} (cs : List (S_mo_412727.Cycle n)) :
    cs.length ≤ (word cs).length := by
  induction cs with
  | nil => simp [word]
  | cons c cs' ih =>
    simp [word]
    omega

lemma canonical_length_le {n : ℕ} {cs : List (S_mo_412727.Cycle n)} (h : canonical cs) :
    cs.length ≤ n := by
  have := length_le_word_length cs
  rw [h.1.length_eq, List.length_finRange] at this
  exact this

lemma canonical_head_lt_word_tail {n : ℕ} {c : S_mo_412727.Cycle n} {cs : List (S_mo_412727.Cycle n)}
    (h : canonical (c :: cs)) : ∀ y ∈ c.2 ++ word cs, c.1 < y := by
  rcases h with ⟨_, h1, h2⟩
  intro y hy
  rcases List.mem_append.mp hy with hy1 | hy2
  · exact h1 c (by simp) y hy1
  · simp only [word, List.mem_flatMap] at hy2
    rcases hy2 with ⟨d, hd_mem, hy_d⟩
    have hcd : c.1 < d.1 := (List.pairwise_cons.mp h2).1 d hd_mem
    rcases List.mem_cons.mp hy_d with rfl | hy_d2
    · exact hcd
    · exact lt_trans hcd (h1 d (by simp [hd_mem]) y hy_d2)

lemma canonical_head_zero {n : ℕ} {c : S_mo_412727.Cycle n} {cs : List (S_mo_412727.Cycle n)}
    (h : canonical (c :: cs)) : c.1 = ⟨0, Fin.pos c.1⟩ := by
  let z : Fin n := ⟨0, Fin.pos c.1⟩
  have hz_mem : z ∈ word (c :: cs) :=
    h.1.mem_iff.mpr (List.mem_finRange z)
  simp only [word, List.flatMap_cons, List.mem_append, List.mem_cons] at hz_mem
  have hle : z ≤ c.1 := Fin.mk_le_mk.mpr (Nat.zero_le _)
  rcases hz_mem with h1 | hz_tail
  · rcases h1 with hzc | hz2
    · exact hzc.symm
    · have hlt := canonical_head_lt_word_tail h z (List.mem_append_left _ hz2)
      exact absurd hlt (not_lt.mpr hle)
  · have hlt := canonical_head_lt_word_tail h z (List.mem_append_right _ hz_tail)
    exact absurd hlt (not_lt.mpr hle)

lemma canonical_map_orderEmb {m n : ℕ} (e : Fin m ↪o Fin n) {cs : List (S_mo_412727.Cycle m)}
    (h1 : ∀ c ∈ cs, ∀ x ∈ c.2, c.1 < x) (h2 : cs.Pairwise (fun c d => c.1 < d.1)) :
    (∀ c ∈ cs.map (fun c => (e c.1, c.2.map e)), ∀ x ∈ c.2, c.1 < x) ∧
      (cs.map (fun c => (e c.1, c.2.map e))).Pairwise (fun c d => c.1 < d.1) := by
  refine ⟨?_, ?_⟩
  · intro c hc x hx
    simp only [List.mem_map] at hc
    rcases hc with ⟨d, hd, rfl⟩
    simp only [List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact e.lt_iff_lt.mpr (h1 d hd y hy)
  · rw [List.pairwise_map]
    exact h2.imp (fun {c d} hcd => e.lt_iff_lt.mpr hcd)

lemma word_map_cycle {m n : ℕ} (f : Fin m → Fin n) (cs : List (S_mo_412727.Cycle m)) :
    word (cs.map (fun c => (f c.1, c.2.map f))) = (word cs).map f := by
  induction cs with
  | nil => simp [word]
  | cons c cs' ih =>
    simp only [word, List.map_cons, List.flatMap_cons, List.map_append] at ih ⊢
    rw [ih]

lemma perm_of_nodup_len {m : ℕ} {l : List (Fin m)} (hnd : l.Nodup) (hlen : l.length = m) :
    l.Perm (List.finRange m) := by
  apply (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange m)).mpr
  intro x
  simp only [List.mem_finRange, iff_true]
  have hcard : l.toFinset.card = (Finset.univ : Finset (Fin m)).card := by
    rw [List.toFinset_card_of_nodup hnd, hlen, Finset.card_fin]
  have huniv : l.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
  exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ x)

end BasicDefs

section WordStats

lemma oddAscents_map_orderEmb {m n : ℕ} (e : Fin m ↪o Fin n) :
    ∀ (run : ℕ) (w : List (Fin m)), oddAscents run (w.map e) = oddAscents run w
  | _, [] => rfl
  | run, x :: xs => by
    simp only [List.map_cons, oddAscents]
    have hall : (xs.map e).all (fun y => decide (e x < y)) = xs.all (fun y => decide (x < y)) := by
      rw [List.all_map]
      congr 1
      funext y
      simp [e.lt_iff_lt]
    rw [hall]
    split_ifs
    · rw [oddAscents_map_orderEmb e 0 xs]
    · rw [oddAscents_map_orderEmb e (run + 1) xs]

lemma rlMinCount_map_orderEmb {m n : ℕ} (e : Fin m ↪o Fin n) :
    ∀ (w : List (Fin m)), rlMinCount (w.map e) = rlMinCount w
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, rlMinCount]
    have hall : (xs.map e).all (fun y => decide (e x < y)) = xs.all (fun y => decide (x < y)) := by
      rw [List.all_map]
      congr 1
      funext y
      simp [e.lt_iff_lt]
    rw [hall, rlMinCount_map_orderEmb e xs]

lemma oddAscents_append_zero_cons {n : ℕ} :
    ∀ (run : ℕ) (A B : List (Fin (n + 1))),
      (∀ x ∈ A, (0 : Fin (n + 1)) < x) → (∀ y ∈ B, (0 : Fin (n + 1)) < y) →
      oddAscents run (A ++ 0 :: B) = (run + A.length + 1) % 2 + oddAscents 0 B
  | run, [], B, _, hB => by
    simp only [List.nil_append, List.length_nil, Nat.add_zero]
    simp only [oddAscents]
    have hall : B.all (fun y => decide ((0 : Fin (n + 1)) < y)) = true := by
      rw [List.all_eq_true]
      intro y hy
      exact decide_eq_true (hB y hy)
    rw [hall]
    simp
  | run, x :: A, B, hA, hB => by
    simp only [List.cons_append, oddAscents]
    have hx : (0 : Fin (n + 1)) < x := hA x (by simp)
    have hall : (A ++ 0 :: B).all (fun y => decide (x < y)) = false := by
      by_contra htrue
      have h' : (A ++ 0 :: B).all (fun y => decide (x < y)) = true := by
        cases h : (A ++ 0 :: B).all (fun y => decide (x < y)) <;> simp_all
      rw [List.all_eq_true] at h'
      have h0 := of_decide_eq_true (h' 0 (by simp))
      exact absurd (lt_trans hx h0) (lt_irrefl _)
    rw [hall]
    simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
    rw [oddAscents_append_zero_cons (run + 1) A B (fun z hz => hA z (by simp [hz])) hB]
    ring_nf

lemma rlMinCount_append_zero_cons {n : ℕ} :
    ∀ (A B : List (Fin (n + 1))),
      (∀ x ∈ A, (0 : Fin (n + 1)) < x) → (∀ y ∈ B, (0 : Fin (n + 1)) < y) →
      rlMinCount (A ++ 0 :: B) = 1 + rlMinCount B
  | [], B, _, hB => by
    simp only [List.nil_append, rlMinCount]
    have hall : B.all (fun y => decide ((0 : Fin (n + 1)) < y)) = true := by
      rw [List.all_eq_true]
      intro y hy
      exact decide_eq_true (hB y hy)
    rw [hall]
    simp
  | x :: A, B, hA, hB => by
    simp only [List.cons_append, rlMinCount]
    have hx : (0 : Fin (n + 1)) < x := hA x (by simp)
    have hall : (A ++ 0 :: B).all (fun y => decide (x < y)) = false := by
      by_contra htrue
      have h' : (A ++ 0 :: B).all (fun y => decide (x < y)) = true := by
        cases h : (A ++ 0 :: B).all (fun y => decide (x < y)) <;> simp_all
      rw [List.all_eq_true] at h'
      have h0 := of_decide_eq_true (h' 0 (by simp))
      exact absurd (lt_trans hx h0) (lt_irrefl _)
    rw [hall]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact rlMinCount_append_zero_cons A B (fun z hz => hA z (by simp [hz])) hB

end WordStats

section CutCycles

def cutCycles {n : ℕ} (cur : Fin n) : List (Fin n) → List Bool → List (S_mo_412727.Cycle n)
  | [], _ => [(cur, [])]
  | y :: ys, bs =>
    if ys.all (fun z => decide (y < z)) then
      match bs with
      | [] => [(cur, y :: ys)]
      | true :: bs' => (cur, []) :: cutCycles y ys bs'
      | false :: bs' =>
        match cutCycles cur ys bs' with
        | [] => [(cur, y :: ys)]
        | c :: cs => (c.1, y :: c.2) :: cs
    else
      match cutCycles cur ys bs with
      | [] => [(cur, y :: ys)]
      | c :: cs => (c.1, y :: c.2) :: cs

def extractChoices {n : ℕ} : List (S_mo_412727.Cycle n) → List Bool
  | [] => []
  | [(_, [])] => []
  | (_, []) :: d :: cs => true :: extractChoices (d :: cs)
  | (a, y :: ys) :: cs =>
    if (ys ++ word cs).all (fun z => decide (y < z)) then
      false :: extractChoices ((a, ys) :: cs)
    else
      extractChoices ((a, ys) :: cs)

lemma cutCycles_head_fst {n : ℕ} (cur : Fin n) (rest : List (Fin n)) (bs : List Bool) :
    ∃ t cs, cutCycles cur rest bs = (cur, t) :: cs := by
  induction rest generalizing cur bs with
  | nil => exact ⟨[], [], rfl⟩
  | cons y ys ih =>
    simp only [cutCycles]
    split_ifs
    · cases bs with
      | nil => exact ⟨y :: ys, [], rfl⟩
      | cons b bs' =>
        cases b with
        | true => exact ⟨[], cutCycles y ys bs', rfl⟩
        | false =>
          obtain ⟨t, cs, h⟩ := ih cur bs'
          dsimp only
          rw [h]
          exact ⟨y :: t, cs, rfl⟩
    · obtain ⟨t, cs, h⟩ := ih cur bs
      rw [h]
      exact ⟨y :: t, cs, rfl⟩

lemma word_cutCycles {n : ℕ} (cur : Fin n) (rest : List (Fin n)) (bs : List Bool)
    (hbs : bs.length = rlMinCount rest) :
    word (cutCycles cur rest bs) = cur :: rest := by
  induction rest generalizing cur bs with
  | nil => simp [cutCycles, word]
  | cons y ys ih =>
    simp only [rlMinCount] at hbs
    simp only [cutCycles]
    split_ifs with hmin
    · simp only [hmin, ↓reduceIte] at hbs
      cases bs with
      | nil => simp only [List.length_nil] at hbs; omega
      | cons b bs' =>
        simp only [List.length_cons] at hbs
        have hbs' : bs'.length = rlMinCount ys := by omega
        cases b with
        | true =>
          dsimp only
          simp only [word, List.flatMap_cons, List.cons_append, List.nil_append]
          exact congrArg (cur :: ·) (ih y bs' hbs')
        | false =>
          dsimp only
          obtain ⟨t, cs, hcut⟩ := cutCycles_head_fst cur ys bs'
          have hw := ih cur bs' hbs'
          rw [hcut] at hw ⊢
          simp only [word, List.flatMap_cons, List.cons_append] at hw ⊢
          have htail : t ++ List.flatMap (fun c => c.1 :: c.2) cs = ys := (List.cons.inj hw).2
          rw [htail]
    · simp only [hmin, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hbs
      obtain ⟨t, cs, hcut⟩ := cutCycles_head_fst cur ys bs
      have hw := ih cur bs hbs
      rw [hcut] at hw ⊢
      simp only [word, List.flatMap_cons, List.cons_append] at hw ⊢
      have htail : t ++ List.flatMap (fun c => c.1 :: c.2) cs = ys := (List.cons.inj hw).2
      rw [htail]

lemma cutCycles_inv {n : ℕ} (cur : Fin n) (rest : List (Fin n)) (bs : List Bool)
    (hcur : ∀ z ∈ rest, cur < z) (hbs : bs.length = rlMinCount rest) :
    (∀ c ∈ cutCycles cur rest bs, c.1 = cur ∨ c.1 ∈ rest) ∧
      (∀ c ∈ cutCycles cur rest bs, ∀ z ∈ c.2, c.1 < z) ∧
      (cutCycles cur rest bs).Pairwise (fun c d => c.1 < d.1) := by
  induction rest generalizing cur bs with
  | nil =>
    simp [cutCycles]
  | cons y ys ih =>
    simp only [rlMinCount] at hbs
    simp only [cutCycles]
    split_ifs with hmin
    · simp only [hmin, ↓reduceIte] at hbs
      have hy_lt : ∀ z ∈ ys, y < z := fun z hz =>
        of_decide_eq_true ((List.all_eq_true.mp hmin) z hz)
      cases bs with
      | nil => simp only [List.length_nil] at hbs; omega
      | cons b bs' =>
        simp only [List.length_cons] at hbs
        have hbs' : bs'.length = rlMinCount ys := by omega
        cases b with
        | true =>
          dsimp only
          obtain ⟨hmem, hcyc, hpw⟩ := ih y bs' hy_lt hbs'
          refine ⟨?_, ?_, ?_⟩
          · intro c hc
            simp only [List.mem_cons] at hc
            rcases hc with rfl | hc'
            · left; rfl
            · rcases hmem c hc' with h1 | h2
              · right; simp [h1]
              · right; simp [h2]
          · intro c hc z hz
            simp only [List.mem_cons] at hc
            rcases hc with rfl | hc'
            · simp at hz
            · exact hcyc c hc' z hz
          · rw [List.pairwise_cons]
            refine ⟨fun d hd => ?_, hpw⟩
            rcases hmem d hd with h1 | h2
            · rw [h1]; exact hcur y (by simp)
            · exact hcur d.1 (by simp [h2])
        | false =>
          dsimp only
          obtain ⟨t, cs, hcut⟩ := cutCycles_head_fst cur ys bs'
          obtain ⟨hmem, hcyc, hpw⟩ :=
            ih cur bs' (fun z hz => hcur z (by simp [hz])) hbs'
          rw [hcut] at hmem hcyc hpw ⊢
          refine ⟨?_, ?_, ?_⟩
          · intro c hc
            simp only [List.mem_cons] at hc
            rcases hc with rfl | hc'
            · left; rfl
            · rcases hmem c (by simp [hc']) with h1 | h2
              · left; exact h1
              · right; simp [h2]
          · intro c hc z hz
            simp only [List.mem_cons] at hc
            rcases hc with rfl | hc'
            · simp only [List.mem_cons] at hz
              rcases hz with hzy | hz'
              · exact hzy ▸ hcur y (by simp)
              · exact hcyc (cur, t) (by simp) z hz'
            · exact hcyc c (by simp [hc']) z hz
          · simp only [List.pairwise_cons] at hpw ⊢
            exact hpw
    · simp only [hmin, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hbs
      obtain ⟨t, cs, hcut⟩ := cutCycles_head_fst cur ys bs
      obtain ⟨hmem, hcyc, hpw⟩ :=
        ih cur bs (fun z hz => hcur z (by simp [hz])) hbs
      rw [hcut] at hmem hcyc hpw ⊢
      refine ⟨?_, ?_, ?_⟩
      · intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc'
        · left; rfl
        · rcases hmem c (by simp [hc']) with h1 | h2
          · left; exact h1
          · right; simp [h2]
      · intro c hc z hz
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc'
        · simp only [List.mem_cons] at hz
          rcases hz with hzy | hz'
          · exact hzy ▸ hcur y (by simp)
          · exact hcyc (cur, t) (by simp) z hz'
        · exact hcyc c (by simp [hc']) z hz
      · simp only [List.pairwise_cons] at hpw ⊢
        exact hpw

lemma extractChoices_cutCycles {n : ℕ} (cur : Fin n) (rest : List (Fin n)) (bs : List Bool)
    (hbs : bs.length = rlMinCount rest) :
    extractChoices (cutCycles cur rest bs) = bs := by
  induction rest generalizing cur bs with
  | nil =>
    simp only [rlMinCount] at hbs
    cases bs with
    | nil => simp [cutCycles, extractChoices]
    | cons _ _ => simp only [List.length_cons] at hbs; omega
  | cons y ys ih =>
    simp only [rlMinCount] at hbs
    simp only [cutCycles]
    split_ifs with hmin
    · simp only [hmin, ↓reduceIte] at hbs
      cases bs with
      | nil => simp only [List.length_nil] at hbs; omega
      | cons b bs' =>
        simp only [List.length_cons] at hbs
        have hbs' : bs'.length = rlMinCount ys := by omega
        cases b with
        | true =>
          dsimp only
          obtain ⟨t, cs, hcut⟩ := cutCycles_head_fst y ys bs'
          rw [hcut, extractChoices, ← hcut, ih y bs' hbs']
        | false =>
          dsimp only
          obtain ⟨t, cs, hcut⟩ := cutCycles_head_fst cur ys bs'
          have hw := word_cutCycles cur ys bs' hbs'
          rw [hcut] at hw ⊢
          simp only [word, List.flatMap_cons] at hw
          have htail : t ++ word cs = ys := (List.cons.inj hw).2
          simp only [extractChoices, htail, hmin, ↓reduceIte, ← hcut, ih cur bs' hbs']
    · simp only [hmin, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hbs
      obtain ⟨t, cs, hcut⟩ := cutCycles_head_fst cur ys bs
      have hw := word_cutCycles cur ys bs hbs
      rw [hcut] at hw ⊢
      simp only [word, List.flatMap_cons] at hw
      have htail : t ++ word cs = ys := (List.cons.inj hw).2
      simp only [extractChoices, htail, hmin, Bool.false_eq_true, ↓reduceIte, ← hcut, ih cur bs hbs]

lemma extractChoices_length_and_inv_aux {n : ℕ} :
    ∀ N : ℕ, ∀ cs : List (S_mo_412727.Cycle n), cs.length + (word cs).length ≤ N →
      (∀ c ∈ cs, ∀ z ∈ c.2, c.1 < z) → cs.Pairwise (fun c d => c.1 < d.1) →
      ∀ c cs', cs = c :: cs' →
        (extractChoices cs).length = rlMinCount (c.2 ++ word cs') ∧
        cutCycles c.1 (c.2 ++ word cs') (extractChoices cs) = cs
  | N, cs, hN, hcyc, hpw, (a, t), cs', hcs => by
    subst hcs
    rcases N with _ | N
    · simp [word] at hN
    · cases t with
      | nil =>
        cases cs' with
        | nil =>
          simp [word, extractChoices, rlMinCount, cutCycles]
        | cons d ds =>
          have hlt : ∀ z ∈ d.2 ++ word ds, d.1 < z := by
            intro z hz
            rcases List.mem_append.mp hz with hz1 | hz2
            · exact hcyc d (by simp) z hz1
            · simp only [word, List.mem_flatMap] at hz2
              rcases hz2 with ⟨e, he, hze⟩
              have hde : d.1 < e.1 := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 e he
              rcases List.mem_cons.mp hze with rfl | hze2
              · exact hde
              · exact lt_trans hde (hcyc e (by simp [he]) z hze2)
          have hall : (d.2 ++ word ds).all (fun z => decide (d.1 < z)) = true := by
            rw [List.all_eq_true]
            intro z hz
            exact decide_eq_true (hlt z hz)
          have hN' : (d :: ds).length + (word (d :: ds)).length ≤ N := by
            simp only [word, List.flatMap_cons, List.length_cons, List.length_append] at hN ⊢
            omega
          have hcyc' : ∀ c ∈ d :: ds, ∀ z ∈ c.2, c.1 < z :=
            fun c hc => hcyc c (by simp [hc])
          have hpw' : (d :: ds).Pairwise (fun c e => c.1 < e.1) :=
            (List.pairwise_cons.mp hpw).2
          obtain ⟨hlen', hcut'⟩ :=
            extractChoices_length_and_inv_aux N (d :: ds) hN' hcyc' hpw' d ds rfl
          simp only [List.nil_append, word_cons_eq, extractChoices, rlMinCount, hall, ↓reduceIte,
            List.length_cons, cutCycles]
          refine ⟨by omega, ?_⟩
          rw [hcut']
      | cons y ys =>
        have hN' : ((a, ys) :: cs').length + (word ((a, ys) :: cs')).length ≤ N := by
          simp only [word, List.flatMap_cons, List.length_cons, List.length_append] at hN ⊢
          omega
        have hcyc' : ∀ c ∈ (a, ys) :: cs', ∀ z ∈ c.2, c.1 < z := by
          intro c hc z hz
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hc'
          · exact hcyc (a, y :: ys) (by simp) z (by simp [hz])
          · exact hcyc c (by simp [hc']) z hz
        have hpw' : ((a, ys) :: cs').Pairwise (fun c d => c.1 < d.1) := by
          simpa [List.pairwise_cons] using hpw
        obtain ⟨hlen', hcut'⟩ :=
          extractChoices_length_and_inv_aux N ((a, ys) :: cs') hN' hcyc' hpw' (a, ys) cs' rfl
        dsimp only at hlen' hcut'
        simp only [List.cons_append, extractChoices, rlMinCount, cutCycles]
        split_ifs with hmin
        · refine ⟨by simp [hlen']; omega, ?_⟩
          simp only [hcut']
        · refine ⟨by simpa using hlen', ?_⟩
          simp only [hcut']

end CutCycles

section PermReduction

noncomputable def P (m k : ℕ) : ℕ :=
  ∑ u : PermWords m, if oddAscents 0 u.val = k then 2 ^ rlMinCount u.val else 0

lemma permSucc_map_mem {m : ℕ} {u : List (Fin m)} (hu : u.Perm (List.finRange m)) :
    (0 :: u.map Fin.succ).Perm (List.finRange (m + 1)) := by
  rw [List.finRange_succ]
  exact List.Perm.cons 0 (hu.map Fin.succ)

lemma perm_word_zero_cons {m : ℕ} {w : List (Fin (m + 1))} (hw : w.Perm (List.finRange (m + 1)))
    (hw0 : ∃ t, w = 0 :: t) :
    ∃ u : PermWords m, w = 0 :: u.val.map Fin.succ := by
  rcases hw0 with ⟨t, rfl⟩
  have hnodup : (0 :: t).Nodup := hw.nodup_iff.mpr (List.nodup_finRange (m + 1))
  have h0t : (0 : Fin (m + 1)) ∉ t := (List.nodup_cons.mp hnodup).1
  have ht_nd : t.Nodup := (List.nodup_cons.mp hnodup).2
  have ht_len : t.length = m := by
    have := hw.length_eq
    simp at this
    exact this
  let u_list : List (Fin m) := t.pmap (fun x hx => x.pred (fun h => h0t (h ▸ hx))) (fun _ h => h)
  have hu_map : u_list.map Fin.succ = t := by
    simp only [u_list, List.map_pmap, Fin.succ_pred, List.pmap_eq_map, List.map_id']
  have hu_nd : u_list.Nodup := (hu_map ▸ ht_nd).of_map _
  have hu_len : u_list.length = m := by simp [u_list, ht_len]
  exact ⟨⟨u_list, perm_of_nodup_len hu_nd hu_len⟩, by rw [hu_map]⟩

noncomputable def permSuccEquiv (m : ℕ) :
    Permutations (m + 1) ≃ Σ u : PermWords m, (Fin (rlMinCount u.val) → Bool) := by
  refine (Equiv.ofBijective
    (fun (x : Σ u : PermWords m, (Fin (rlMinCount u.val) → Bool)) =>
      (⟨cutCycles (0 : Fin (m + 1)) (x.1.val.map Fin.succ) (List.ofFn x.2), by
        have hlen : (List.ofFn x.2).length = rlMinCount (x.1.val.map Fin.succ) := by
          rw [List.length_ofFn]
          change rlMinCount x.1.val = rlMinCount (x.1.val.map (Fin.succOrderEmb m))
          exact (rlMinCount_map_orderEmb (Fin.succOrderEmb m) x.1.val).symm
        have hw := word_cutCycles (0 : Fin (m + 1)) (x.1.val.map Fin.succ) (List.ofFn x.2) hlen
        have hperm : (word (cutCycles (0 : Fin (m + 1)) (x.1.val.map Fin.succ) (List.ofFn x.2))).Perm
            (List.finRange (m + 1)) := by
          rw [hw]
          exact permSucc_map_mem x.1.prop
        have h0lt : ∀ z ∈ x.1.val.map Fin.succ, (0 : Fin (m + 1)) < z := by
          intro z hz
          simp only [List.mem_map] at hz
          rcases hz with ⟨a, _, rfl⟩
          exact Fin.succ_pos a
        obtain ⟨_, hcyc, hpw⟩ := cutCycles_inv 0 (x.1.val.map Fin.succ) (List.ofFn x.2) h0lt hlen
        exact ⟨hperm, hcyc, hpw⟩⟩ : Permutations (m + 1)))
    ⟨?_, ?_⟩).symm
  · rintro ⟨u₁, f₁⟩ ⟨u₂, f₂⟩ h
    have hcs : cutCycles (0 : Fin (m + 1)) (u₁.val.map Fin.succ) (List.ofFn f₁) =
        cutCycles (0 : Fin (m + 1)) (u₂.val.map Fin.succ) (List.ofFn f₂) :=
      congrArg Subtype.val h
    have hlen1 : (List.ofFn f₁).length = rlMinCount (u₁.val.map Fin.succ) := by
      rw [List.length_ofFn]
      change rlMinCount u₁.val = rlMinCount (u₁.val.map (Fin.succOrderEmb m))
      exact (rlMinCount_map_orderEmb (Fin.succOrderEmb m) u₁.val).symm
    have hlen2 : (List.ofFn f₂).length = rlMinCount (u₂.val.map Fin.succ) := by
      rw [List.length_ofFn]
      change rlMinCount u₂.val = rlMinCount (u₂.val.map (Fin.succOrderEmb m))
      exact (rlMinCount_map_orderEmb (Fin.succOrderEmb m) u₂.val).symm
    have hw₁ := word_cutCycles (0 : Fin (m + 1)) (u₁.val.map Fin.succ) (List.ofFn f₁) hlen1
    have hw₂ := word_cutCycles (0 : Fin (m + 1)) (u₂.val.map Fin.succ) (List.ofFn f₂) hlen2
    have hw_eq : u₁.val.map Fin.succ = u₂.val.map Fin.succ := by
      have := congrArg word hcs
      rw [hw₁, hw₂] at this
      exact (List.cons.inj this).2
    have hu_eq : u₁ = u₂ := Subtype.ext (List.map_injective_iff.mpr (Fin.succ_injective m) hw_eq)
    subst hu_eq
    have hbs := congrArg extractChoices hcs
    rw [extractChoices_cutCycles _ _ _ hlen1, extractChoices_cutCycles _ _ _ hlen2] at hbs
    have hf_eq : f₁ = f₂ := by
      funext i
      have := congrArg (fun l => l[i.val]?) hbs
      simpa using this
    rw [hf_eq]
  · intro p
    cases hp : p.val with
    | nil =>
      exfalso
      have := p.prop.1
      rw [hp, word, List.flatMap_nil] at this
      have hlen := this.length_eq
      simp at hlen
    | cons c cs' =>
      have hc0 : c.1 = 0 := canonical_head_zero (hp ▸ p.prop)
      have hw : word p.val = 0 :: (c.2 ++ word cs') := by
        rw [hp, word_cons_eq, hc0]
      obtain ⟨u, hu⟩ := perm_word_zero_cons (hw ▸ p.prop.1) ⟨c.2 ++ word cs', rfl⟩
      have htail : c.2 ++ word cs' = u.val.map Fin.succ := (List.cons.inj hu).2
      have hp' : canonical (c :: cs') := hp ▸ p.prop
      obtain ⟨hlen_ex, hcut_ex⟩ :=
        extractChoices_length_and_inv_aux (p.val.length + (word p.val).length)
          p.val le_rfl p.prop.2.1 p.prop.2.2 c cs' hp
      rw [htail] at hlen_ex
      rw [hc0, htail] at hcut_ex
      have hrl : rlMinCount (u.val.map Fin.succ) = rlMinCount u.val := by
        change rlMinCount (u.val.map (Fin.succOrderEmb m)) = rlMinCount u.val
        exact rlMinCount_map_orderEmb (Fin.succOrderEmb m) u.val
      rw [hrl] at hlen_ex
      let f : Fin (rlMinCount u.val) → Bool :=
        fun i => (extractChoices p.val)[i.val]'(by omega)
      have hofFn : List.ofFn f = extractChoices p.val := by
        apply List.ext_getElem
        · simp [hlen_ex]
        · intro i hi₁ hi₂
          simp [f]
      refine ⟨⟨u, f⟩, Subtype.ext ?_⟩
      change cutCycles 0 (u.val.map Fin.succ) (List.ofFn f) = p.val
      rw [hofFn, hcut_ex]

lemma permSuccEquiv_word {m : ℕ} (p : Permutations (m + 1)) :
    word p.val = 0 :: (permSuccEquiv m p).1.val.map Fin.succ := by
  obtain ⟨⟨u, f⟩, rfl⟩ := (permSuccEquiv m).symm.surjective p
  simp only [Equiv.apply_symm_apply]
  have hlen : (List.ofFn f).length = rlMinCount (u.val.map Fin.succ) := by
    rw [List.length_ofFn]
    change rlMinCount u.val = rlMinCount (u.val.map (Fin.succOrderEmb m))
    exact (rlMinCount_map_orderEmb (Fin.succOrderEmb m) u.val).symm
  exact word_cutCycles 0 (u.val.map Fin.succ) (List.ofFn f) hlen

lemma permSuccEquiv_oddAscents {m : ℕ} (p : Permutations (m + 1)) :
    oddAscents 0 (word p.val) = 1 + oddAscents 0 (permSuccEquiv m p).1.val := by
  rw [permSuccEquiv_word]
  have h := oddAscents_append_zero_cons 0 [] ((permSuccEquiv m p).1.val.map Fin.succ)
    (by simp) (by intro y hy; simp only [List.mem_map] at hy; rcases hy with ⟨a, _, rfl⟩; exact Fin.succ_pos a)
  simp only [List.nil_append, List.length_nil, Nat.zero_add, Nat.one_mod] at h
  rw [h]
  change 1 + oddAscents 0 ((permSuccEquiv m p).1.val.map (Fin.succOrderEmb m)) = _
  rw [oddAscents_map_orderEmb (Fin.succOrderEmb m)]

private noncomputable instance instFintypePermutations (n : ℕ) : Fintype (Permutations n) :=
  match n with
  | 0 =>
    Fintype.ofEquiv Unit
      { toFun := fun _ => ⟨[], by simp [canonical, word]⟩
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := fun ⟨cs, hcs⟩ => by
          apply Subtype.ext
          cases cs with
          | nil => rfl
          | cons c _ => exact Fin.elim0 c.1 }
  | m + 1 => Fintype.ofEquiv _ (permSuccEquiv m).symm

lemma card_permutations_succ (m k : ℕ) :
    Fintype.card {p : Permutations (m + 1) // oddAscents 0 (word p.val) = k} =
      if k = 0 then 0 else P m (k - 1) := by
  let e : {p : Permutations (m + 1) // oddAscents 0 (word p.val) = k} ≃
      {x : (Σ u : PermWords m, (Fin (rlMinCount u.val) → Bool)) // 1 + oddAscents 0 x.1.val = k} :=
    { toFun := fun ⟨p, hp⟩ => ⟨permSuccEquiv m p, by rw [← permSuccEquiv_oddAscents p]; exact hp⟩
      invFun := fun ⟨x, hx⟩ => ⟨(permSuccEquiv m).symm x, by
        rw [permSuccEquiv_oddAscents, Equiv.apply_symm_apply]
        exact hx⟩
      left_inv := fun ⟨p, _⟩ => Subtype.ext ((permSuccEquiv m).symm_apply_apply p)
      right_inv := fun ⟨x, _⟩ => Subtype.ext ((permSuccEquiv m).apply_symm_apply x) }
  rw [Fintype.card_congr e, Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma]
  have hrow : ∀ u : PermWords m,
      (∑ _f : Fin (rlMinCount u.val) → Bool, if 1 + oddAscents 0 u.val = k then 1 else 0) =
      if 1 + oddAscents 0 u.val = k then 2 ^ rlMinCount u.val else 0 := by
    intro u
    simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]
  simp_rw [hrow]
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte, P]
    refine Finset.sum_congr rfl fun u _ => ?_
    have heq : (1 + oddAscents 0 u.val = k) ↔ (oddAscents 0 u.val = k - 1) := by omega
    simp [heq]

end PermReduction

section PermWordsDecomp

lemma append_cons_inj {α : Type*} {a : α} {A₁ A₂ B₁ B₂ : List α}
    (h1 : a ∉ A₁) (h2 : a ∉ A₂) (h : A₁ ++ a :: B₁ = A₂ ++ a :: B₂) :
    A₁ = A₂ ∧ B₁ = B₂ := by
  induction A₁ generalizing A₂ with
  | nil =>
    cases A₂ with
    | nil => simpa using h
    | cons x A₂' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exfalso
      exact h2 (h.1 ▸ List.mem_cons_self)
  | cons x A₁' ih =>
    cases A₂ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exfalso
      exact h1 (h.1.symm ▸ List.mem_cons_self)
    | cons y A₂' =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, hrest⟩ := h
      obtain ⟨hA, hB⟩ := ih (fun hm => h1 (by simp [hm])) (fun hm => h2 (by simp [hm])) hrest
      exact ⟨congrArg (x :: ·) hA, hB⟩

lemma emb_compl_card {m d : ℕ} (f : Fin d ↪ Fin m) :
    ((Finset.image f Finset.univ)ᶜ : Finset (Fin m)).card = m - d := by
  rw [Finset.card_compl, Finset.card_image_of_injective _ f.injective, Finset.card_fin,
    Fintype.card_fin]

def complOrderEmb {m d : ℕ} (f : Fin d ↪ Fin m) : Fin (m - d) ↪o Fin (m + 1) :=
  (((Finset.image f Finset.univ)ᶜ : Finset (Fin m)).orderEmbOfFin (emb_compl_card f)).trans
    (Fin.succOrderEmb m)

lemma complOrderEmb_mem {m d : ℕ} (f : Fin d ↪ Fin m) (i : Fin (m - d)) :
    ∃ x : Fin m, x ∉ Set.range f ∧
      complOrderEmb f i = Fin.succ x := by
  let S := (Finset.image f Finset.univ)ᶜ
  have hx : S.orderEmbOfFin (emb_compl_card f) i ∈ S :=
    Finset.orderEmbOfFin_mem S (emb_compl_card f) i
  refine ⟨S.orderEmbOfFin (emb_compl_card f) i, ?_, rfl⟩
  simp only [S, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hx
  exact fun ⟨a, ha⟩ => hx a ha

noncomputable def complPull {m d : ℕ} (f : Fin d ↪ Fin m) (y : Fin (m + 1))
    (hy0 : y ≠ 0) (hyf : ∀ i : Fin d, Fin.succ (f i) ≠ y) : Fin (m - d) :=
  let S := (Finset.image f Finset.univ)ᶜ
  (S.orderIsoOfFin (emb_compl_card f)).symm ⟨y.pred hy0, by
    simp only [S, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    exact hyf i (by rw [hi, Fin.succ_pred])⟩

lemma complOrderEmb_complPull {m d : ℕ} (f : Fin d ↪ Fin m) (y : Fin (m + 1))
    (hy0 : y ≠ 0) (hyf : ∀ i : Fin d, Fin.succ (f i) ≠ y) :
    complOrderEmb f (complPull f y hy0 hyf) = y := by
  dsimp [complPull, complOrderEmb]
  change Fin.succ (((Finset.image f Finset.univ)ᶜ.orderIsoOfFin (emb_compl_card f)
    (((Finset.image f Finset.univ)ᶜ.orderIsoOfFin (emb_compl_card f)).symm ⟨y.pred hy0, _⟩)).val) = y
  simp

lemma perm_of_nodup_split {m d : ℕ} (f : Fin d ↪ Fin m) (v : PermWords (m - d)) :
    ((List.ofFn f).map Fin.succ ++ 0 :: v.val.map (complOrderEmb f)).Perm
      (List.finRange (m + 1)) := by
  apply (List.perm_ext_iff_of_nodup _ (List.nodup_finRange (m + 1))).mpr
  · intro z
    simp only [List.mem_finRange, iff_true, List.mem_append, List.mem_cons, List.mem_map]
    rcases Fin.eq_zero_or_eq_succ z with rfl | ⟨x, rfl⟩
    · right; left; rfl
    · by_cases hx : x ∈ Finset.image f Finset.univ
      · left
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨i, rfl⟩
        exact ⟨f i, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩
      · right; right
        have hx' : x ∈ (Finset.image f Finset.univ)ᶜ := Finset.mem_compl.mpr hx
        have hrange := Finset.range_orderEmbOfFin (Finset.image f Finset.univ)ᶜ (emb_compl_card f)
        have hx_range : x ∈ Set.range ((Finset.image f Finset.univ)ᶜ.orderEmbOfFin (emb_compl_card f)) := by
          rw [hrange]
          exact hx'
        rcases hx_range with ⟨j, rfl⟩
        exact ⟨j, v.prop.mem_iff.mpr (List.mem_finRange j), rfl⟩
  · have hA_nd : ((List.ofFn f).map Fin.succ).Nodup :=
      (List.nodup_ofFn.mpr f.injective).map (Fin.succ_injective m)
    have hB_nd : (v.val.map (complOrderEmb f)).Nodup :=
      (v.prop.nodup_iff.mpr (List.nodup_finRange _)).map (complOrderEmb f).injective
    have h0B : (0 : Fin (m + 1)) ∉ v.val.map (complOrderEmb f) := by
      intro h0
      simp only [List.mem_map] at h0
      rcases h0 with ⟨j, _, hj⟩
      obtain ⟨x, _, hxj⟩ := complOrderEmb_mem f j
      rw [hxj] at hj
      exact Fin.succ_ne_zero x hj
    have h0A : (0 : Fin (m + 1)) ∉ (List.ofFn f).map Fin.succ := by
      intro h0
      simp only [List.mem_map] at h0
      rcases h0 with ⟨x, _, hx⟩
      exact Fin.succ_ne_zero x hx
    have hdisj : List.Disjoint ((List.ofFn f).map Fin.succ) (0 :: v.val.map (complOrderEmb f)) := by
      intro z hzA hzB
      simp only [List.mem_cons] at hzB
      rcases hzB with rfl | hzB'
      · exact h0A hzA
      · simp only [List.mem_map] at hzA hzB'
        rcases hzA with ⟨x, hxA, rfl⟩
        rcases hzB' with ⟨j, _, hj⟩
        obtain ⟨y, hy, hyj⟩ := complOrderEmb_mem f j
        rw [hyj] at hj
        have hxy : x = y := Fin.succ_injective m hj.symm
        subst hxy
        simp only [List.mem_ofFn] at hxA
        exact hy hxA
    exact List.Nodup.append hA_nd (List.nodup_cons.mpr ⟨h0B, hB_nd⟩) hdisj

noncomputable def permWordsSuccFun (m : ℕ)
    (x : Σ d : Fin (m + 1), (Fin d.val ↪ Fin m) × PermWords (m - d.val)) : PermWords (m + 1) :=
  ⟨(List.ofFn x.2.1).map Fin.succ ++ 0 :: x.2.2.val.map (complOrderEmb x.2.1),
    perm_of_nodup_split x.2.1 x.2.2⟩

noncomputable def permWordsSuccEquiv (m : ℕ) :
    PermWords (m + 1) ≃ Σ d : Fin (m + 1), (Fin d.val ↪ Fin m) × PermWords (m - d.val) := by
  refine (Equiv.ofBijective (permWordsSuccFun m) ⟨?_, ?_⟩).symm
  · rintro ⟨d₁, f₁, v₁⟩ ⟨d₂, f₂, v₂⟩ h
    have hw := congrArg Subtype.val h
    have h01 : (0 : Fin (m + 1)) ∉ (List.ofFn f₁).map Fin.succ := by
      simp [Fin.succ_ne_zero]
    have h02 : (0 : Fin (m + 1)) ∉ (List.ofFn f₂).map Fin.succ := by
      simp [Fin.succ_ne_zero]
    obtain ⟨hA, hB⟩ := append_cons_inj h01 h02 hw
    have hd : d₁ = d₂ := by
      have hlen := congrArg List.length hA
      simp only [List.length_map, List.length_ofFn] at hlen
      exact Fin.ext hlen
    subst hd
    have hofFn : List.ofFn f₁ = List.ofFn f₂ :=
      List.map_injective_iff.mpr (Fin.succ_injective m) hA
    have hf : f₁ = f₂ := by
      ext i
      have := congrArg (fun l => l[i.val]?) hofFn
      simpa using Fin.val_eq_of_eq (by simpa using this)
    subst hf
    have hv : v₁ = v₂ :=
      Subtype.ext (List.map_injective_iff.mpr (complOrderEmb f₁).injective hB)
    rw [hv]
  · intro u
    have h0 : (0 : Fin (m + 1)) ∈ u.val := u.prop.mem_iff.mpr (List.mem_finRange 0)
    obtain ⟨A, B, hAB⟩ := List.append_of_mem h0
    have hnd : u.val.Nodup := u.prop.nodup_iff.mpr (List.nodup_finRange (m + 1))
    rw [hAB] at hnd
    have hA_nd : A.Nodup := (List.nodup_append.mp hnd).1
    have hB_nd : B.Nodup := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2
    have h0A : (0 : Fin (m + 1)) ∉ A := fun hm =>
      (List.nodup_append.mp hnd).2.2 0 hm 0 (List.mem_cons.mpr (Or.inl rfl)) rfl
    have h0B : (0 : Fin (m + 1)) ∉ B := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
    have hlen_sum : A.length + 1 + B.length = m + 1 := by
      have := u.prop.length_eq
      rw [hAB, List.length_append, List.length_cons, List.length_finRange] at this
      omega
    let d : Fin (m + 1) := ⟨A.length, by omega⟩
    have hd_val : d.val = A.length := rfl
    let f : Fin d.val ↪ Fin m :=
      ⟨fun i => (A[i.val]).pred (fun h => h0A (h ▸ List.getElem_mem _)), fun i j hij => by
        have h1 : A[i.val] = A[j.val] := by
          have := congrArg Fin.succ hij
          simpa using this
        exact Fin.ext (hA_nd.getElem_inj_iff.mp h1)⟩
    have hA_eq : (List.ofFn f).map Fin.succ = A := by
      apply List.ext_getElem
      · simp [d]
      · intro i hi₁ hi₂
        simp only [List.getElem_map, List.getElem_ofFn, f]
        exact Fin.succ_pred _ (fun h => h0A (h ▸ List.getElem_mem _))
    have hB_pull : ∀ y ∈ B, y ≠ 0 ∧ ∀ i : Fin d.val, Fin.succ (f i) ≠ y := by
      intro y hyB
      refine ⟨fun h => h0B (h ▸ hyB), fun i hi => ?_⟩
      have hxA : Fin.succ (f i) ∈ A := by
        rw [← hA_eq]
        exact List.mem_map.mpr ⟨f i, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩
      rw [← hi] at hyB
      exact (List.nodup_append.mp hnd).2.2 (Fin.succ (f i)) hxA (Fin.succ (f i))
        (List.mem_cons_of_mem _ hyB) rfl
    let v_list : List (Fin (m - d.val)) :=
      B.pmap (fun y hy => complPull f y (hB_pull y hy).1 (hB_pull y hy).2) (fun _ h => h)
    have hv_len : v_list.length = m - d.val := by
      simp [v_list, hd_val]
      omega
    have hmap_B : v_list.map (complOrderEmb f) = B := by
      apply List.ext_getElem
      · simp [v_list]
      · intro i hi₁ hi₂
        simp only [List.getElem_map, List.getElem_pmap, v_list]
        exact complOrderEmb_complPull f _ _ _
    have hv_nd : v_list.Nodup :=
      (hmap_B ▸ hB_nd).of_map (complOrderEmb f)
    have hv_perm : v_list.Perm (List.finRange (m - d.val)) :=
      perm_of_nodup_len hv_nd hv_len
    refine ⟨⟨d, f, ⟨v_list, hv_perm⟩⟩, Subtype.ext ?_⟩
    dsimp [permWordsSuccFun]
    rw [hAB, hA_eq, hmap_B]

lemma permWordsSuccEquiv_symm_stats {m : ℕ}
    (d : Fin (m + 1)) (f : Fin d.val ↪ Fin m) (v : PermWords (m - d.val)) :
    oddAscents 0 ((permWordsSuccEquiv m).symm ⟨d, f, v⟩).val =
        (d.val + 1) % 2 + oddAscents 0 v.val ∧
      rlMinCount ((permWordsSuccEquiv m).symm ⟨d, f, v⟩).val = 1 + rlMinCount v.val := by
  have hval : ((permWordsSuccEquiv m).symm ⟨d, f, v⟩).val =
      (List.ofFn f).map Fin.succ ++ 0 :: v.val.map (complOrderEmb f) := rfl
  rw [hval]
  have hA : ∀ x ∈ (List.ofFn f).map Fin.succ, (0 : Fin (m + 1)) < x := by
    intro x hx
    simp only [List.mem_map] at hx
    rcases hx with ⟨a, _, rfl⟩
    exact Fin.succ_pos a
  have hB : ∀ y ∈ v.val.map (complOrderEmb f), (0 : Fin (m + 1)) < y := by
    intro y hy
    simp only [List.mem_map] at hy
    rcases hy with ⟨j, _, rfl⟩
    obtain ⟨x, _, hxj⟩ := complOrderEmb_mem f j
    rw [hxj]
    exact Fin.succ_pos x
  constructor
  · rw [oddAscents_append_zero_cons 0 _ _ hA hB, oddAscents_map_orderEmb (complOrderEmb f)]
    simp
  · rw [rlMinCount_append_zero_cons _ _ hA hB, rlMinCount_map_orderEmb (complOrderEmb f)]

lemma P_zero (k : ℕ) : P 0 k = if k = 0 then 1 else 0 := by
  have huniv : (Finset.univ : Finset (PermWords 0)) = {⟨[], by simp⟩} := by
    ext ⟨w, hw⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    exact List.eq_nil_of_length_eq_zero (by simpa using hw.length_eq)
  simp only [P, huniv, Finset.sum_singleton, oddAscents, rlMinCount, pow_zero]
  by_cases hk : k = 0 <;> simp [hk, eq_comm]

lemma P_one (k : ℕ) : P 1 k = if k = 1 then 2 else 0 := by
  have huniv : (Finset.univ : Finset (PermWords 1)) = {⟨[0], by simp [List.finRange_succ]⟩} := by
    ext ⟨w, hw⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    cases w with
    | nil => have := hw.length_eq; simp at this
    | cons a t =>
      have ht : t = [] := by have := hw.length_eq; simpa using this
      subst ht
      simp [Subsingleton.elim a 0]
  simp only [P, huniv, Finset.sum_singleton, oddAscents, List.all_nil, ↓reduceIte, rlMinCount]
  by_cases hk : k = 1 <;> simp [hk, eq_comm]

lemma P_succ (m k : ℕ) :
    P (m + 1) k = ∑ d : Fin (m + 1), m.descFactorial d.val * 2 *
      (if (d.val + 1) % 2 = 1 then (if k = 0 then 0 else P (m - d.val) (k - 1))
       else P (m - d.val) k) := by
  unfold P
  rw [Fintype.sum_equiv (permWordsSuccEquiv m) _
    (fun x => if oddAscents 0 ((permWordsSuccEquiv m).symm x).val = k
      then 2 ^ rlMinCount ((permWordsSuccEquiv m).symm x).val else 0)
    (fun u => by simp)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_prod_type]
  have hterm : ∀ (f : Fin d.val ↪ Fin m) (v : PermWords (m - d.val)),
      (if oddAscents 0 ((permWordsSuccEquiv m).symm ⟨d, f, v⟩).val = k
        then 2 ^ rlMinCount ((permWordsSuccEquiv m).symm ⟨d, f, v⟩).val else 0) =
      2 * (if (d.val + 1) % 2 + oddAscents 0 v.val = k then 2 ^ rlMinCount v.val else 0) := by
    intro f v
    obtain ⟨h1, h2⟩ := permWordsSuccEquiv_symm_stats d f v
    rw [h1, h2, pow_add, pow_one]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    smul_eq_mul]
  have hmod : (d.val + 1) % 2 = 0 ∨ (d.val + 1) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  rcases hmod with h0 | h1
  · simp only [h0, zero_ne_one, ↓reduceIte, zero_add]
    simp_rw [← Finset.mul_sum]
    ring
  · simp only [h1, ↓reduceIte]
    by_cases hk : k = 0
    · subst hk
      simp
    · have hsum : ∑ v : PermWords (m - d.val),
          (if 1 + oddAscents 0 v.val = k then 2 ^ rlMinCount v.val else 0) =
          ∑ v : PermWords (m - d.val),
          (if oddAscents 0 v.val = k - 1 then 2 ^ rlMinCount v.val else 0) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        have : (1 + oddAscents 0 v.val = k) ↔ (oddAscents 0 v.val = k - 1) := by omega
        simp [this]
      simp only [hk, ↓reduceIte]
      simp_rw [← Finset.mul_sum, hsum]
      ring

lemma P_two_step (m k : ℕ) :
    P (m + 2) k = 2 * (if k = 0 then 0 else P (m + 1) (k - 1)) + (m + 2) * (m + 1) * P m k := by
  rw [P_succ (m + 1) k, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.zero_add, Nat.descFactorial_zero, Nat.sub_zero, one_mul,
    Nat.one_mod, ↓reduceIte, Fin.val_succ]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.zero_add, Nat.descFactorial_one, Nat.add_sub_cancel, Fin.val_succ]
  have h2mod : (1 + 1) % 2 = 0 := by decide
  simp only [h2mod, zero_ne_one, ↓reduceIte]
  have htail : ∑ x : Fin m, (m + 1).descFactorial (x.val + 2) * 2 *
      (if (x.val + 2 + 1) % 2 = 1 then (if k = 0 then 0 else P (m + 1 - (x.val + 2)) (k - 1))
       else P (m + 1 - (x.val + 2)) k) =
      (m + 1) * m * P m k := by
    cases m with
    | zero => simp
    | succ r =>
      rw [P_succ r k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsub : r + 1 + 1 - (x.val + 2) = r - x.val := by omega
      have hmod : (x.val + 2 + 1) % 2 = (x.val + 1) % 2 := by omega
      have hdesc : (r + 1 + 1).descFactorial (x.val + 2) =
          (r + 1 + 1) * (r + 1) * r.descFactorial x.val := by
        rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ, Nat.mul_assoc]
      rw [hsub, hmod, hdesc]
      ring
  rw [htail]
  ring

end PermWordsDecomp

section OddColouredDecomp

private noncomputable instance instFintypeOddColouredAll (n : ℕ) : Fintype (OddColouredAll n) := by
  haveI : Finite {bs : List Bool // bs.length ≤ n} := by
    refine Finite.of_surjective
      (fun (x : Σ r : Fin (n + 1), (Fin r.val → Bool)) =>
        (⟨List.ofFn x.2, by simp; omega⟩ : {bs : List Bool // bs.length ≤ n}))
      (fun ⟨bs, hbs⟩ => ⟨⟨⟨bs.length, Nat.lt_succ_of_le hbs⟩, fun i => bs[i.val]⟩, by
        apply Subtype.ext; simp [List.ofFn_getElem]⟩)
  haveI : Finite (OddColouredAll n) := by
    let f : OddColouredAll n → Permutations n × {bs : List Bool // bs.length ≤ n} :=
      fun cs => (⟨cs.val.map Prod.fst, cs.prop.1⟩,
        ⟨cs.val.map Prod.snd, by simpa using canonical_length_le cs.prop.1⟩)
    have hinj : Function.Injective f := by
      intro c₁ c₂ h
      apply Subtype.ext
      have h1 := congrArg (fun p => p.1.val) h
      have h2 := congrArg (fun p => p.2.val) h
      dsimp [f] at h1 h2
      apply List.ext_getElem
      · have := congrArg List.length h1
        simpa using this
      · intro i hi₁ hi₂
        have he1 := congrArg (fun l => l[i]?) h1
        have he2 := congrArg (fun l => l[i]?) h2
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
          Option.map_some, Option.some.injEq] at he1 he2
        exact Prod.ext he1 he2
    exact Finite.of_injective f hinj
  exact Fintype.ofFinite _

private noncomputable instance instFintypeOddColoured (n : ℕ) : Fintype (OddColoured n) := by
  haveI : Finite (OddColoured n) := by
    have hinj : Function.Injective (fun q : OddColoured n =>
        (⟨q.val, q.prop.1, q.prop.2.1⟩ : OddColouredAll n)) := by
      intro q₁ q₂ h
      exact Subtype.ext (congrArg (Subtype.val : OddColouredAll n → _) h)
    exact Finite.of_injective _ hinj
  exact Fintype.ofFinite _

noncomputable def Q (n k : ℕ) : ℕ := Fintype.card {q : OddColoured n // q.val.length = k}
noncomputable def R (n k : ℕ) : ℕ := Fintype.card {q : OddColouredAll n // q.val.length = k}

lemma oddColouredAll_ne_nil {n : ℕ} (q : OddColouredAll (n + 1)) : q.val ≠ [] := by
  intro h0
  have := q.prop.1.1.length_eq
  rw [h0] at this
  simp [word] at this

lemma oddColoured_ne_nil {n : ℕ} (q : OddColoured (n + 1)) : q.val ≠ [] := by
  intro h0
  have := q.prop.1.1.length_eq
  rw [h0] at this
  simp [word] at this

lemma R_eq_two_mul_Q (n k : ℕ) : R (n + 1) k = 2 * Q (n + 1) k := by
  let toE : OddColouredAll (n + 1) → OddColoured (n + 1) × Bool := fun q =>
    match q with
    | ⟨[], hprop⟩ => absurd rfl (oddColouredAll_ne_nil ⟨[], hprop⟩)
    | ⟨(c, b) :: cs, hprop⟩ =>
      (⟨(c, false) :: cs, by
        refine ⟨hprop.1, ?_, by simp⟩
        intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hd'
        · exact hprop.2 (c, b) (by simp)
        · exact hprop.2 d (by simp [hd'])⟩, b)
  let invE : OddColoured (n + 1) × Bool → OddColouredAll (n + 1) := fun (q, b) =>
    match q with
    | ⟨[], hprop⟩ => absurd rfl (oddColoured_ne_nil ⟨[], hprop⟩)
    | ⟨(c, b0) :: cs, hprop⟩ =>
      ⟨(c, b) :: cs, by
        refine ⟨hprop.1, ?_⟩
        intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hd'
        · exact hprop.2.1 (c, b0) (by simp)
        · exact hprop.2.1 d (by simp [hd'])⟩
  have hto_len : ∀ q : OddColouredAll (n + 1), (toE q).1.val.length = q.val.length := by
    rintro ⟨l, hl⟩
    cases l with
    | nil => exact absurd rfl (oddColouredAll_ne_nil ⟨[], hl⟩)
    | cons cb cs => rcases cb with ⟨c, b⟩; rfl
  have hinv_len : ∀ (q : OddColoured (n + 1)) (b : Bool),
      (invE (q, b)).val.length = q.val.length := by
    rintro ⟨l, hl⟩ b
    cases l with
    | nil => exact absurd rfl (oddColoured_ne_nil ⟨[], hl⟩)
    | cons cb cs => rcases cb with ⟨c, b0⟩; rfl
  let e : {q : OddColouredAll (n + 1) // q.val.length = k} ≃
      {q : OddColoured (n + 1) // q.val.length = k} × Bool :=
    { toFun := fun ⟨q, hlen⟩ => (⟨(toE q).1, (hto_len q).trans hlen⟩, (toE q).2)
      invFun := fun ⟨⟨q, hlen⟩, b⟩ => ⟨invE (q, b), (hinv_len q b).trans hlen⟩
      left_inv := fun ⟨⟨l, hl⟩, _⟩ => by
        cases l with
        | nil => exact absurd rfl (oddColouredAll_ne_nil ⟨[], hl⟩)
        | cons cb cs => rcases cb with ⟨c, b⟩; rfl
      right_inv := fun ⟨⟨⟨l, hl⟩, _⟩, b⟩ => by
        cases l with
        | nil => exact absurd rfl (oddColoured_ne_nil ⟨[], hl⟩)
        | cons cb cs =>
          rcases cb with ⟨c, b0⟩
          have hb0 : b0 = false := by simpa using hl.2.2
          subst hb0
          rfl }
  unfold R Q
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_bool, mul_comm]

lemma canonical_odd_cycle_split {n d : ℕ} (f : Fin d ↪ Fin n)
    (q' : OddColouredAll (n - d)) :
    canonical (((0 : Fin (n + 1)), (List.ofFn f).map Fin.succ) ::
      (q'.val.map Prod.fst).map (fun c => (complOrderEmb f c.1, c.2.map (complOrderEmb f)))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [word_cons_eq, word_map_cycle]
    have hperm_w : (0 :: ((List.ofFn f).map Fin.succ ++
        (word (q'.val.map Prod.fst)).map (complOrderEmb f))).Perm
        ((List.ofFn f).map Fin.succ ++
          0 :: (word (q'.val.map Prod.fst)).map (complOrderEmb f)) := by
      simpa [List.append_assoc] using
        (List.perm_middle (a := (0 : Fin (n + 1))) (l₁ := (List.ofFn f).map Fin.succ)
          (l₂ := (word (q'.val.map Prod.fst)).map (complOrderEmb f))).symm
    exact hperm_w.trans (perm_of_nodup_split f ⟨word (q'.val.map Prod.fst), q'.prop.1.1⟩)
  · intro c hc x hx
    rcases List.mem_cons.mp hc with rfl | hc'
    · simp only [List.mem_map] at hx
      rcases hx with ⟨a, _, rfl⟩
      exact Fin.succ_pos a
    · rcases List.mem_map.mp hc' with ⟨d', hd', rfl⟩
      exact (canonical_map_orderEmb (complOrderEmb f) q'.prop.1.2.1 q'.prop.1.2.2).1
        _ (List.mem_map.mpr ⟨d', hd', rfl⟩) x hx
  · rw [List.pairwise_cons]
    refine ⟨fun d' hd' => ?_,
      (canonical_map_orderEmb (complOrderEmb f) q'.prop.1.2.1 q'.prop.1.2.2).2⟩
    simp only [List.mem_map] at hd'
    rcases hd' with ⟨e, _, rfl⟩
    obtain ⟨x, _, hxe⟩ := complOrderEmb_mem f e.1
    rw [hxe]
    exact Fin.succ_pos x

noncomputable def oddColouredAllSuccFun (n : ℕ)
    (x : Σ d : {d : Fin (n + 1) // Even d.val},
      Bool × (Fin d.val.val ↪ Fin n) × OddColouredAll (n - d.val.val)) :
    OddColouredAll (n + 1) :=
  ⟨(((0 : Fin (n + 1)), (List.ofFn x.2.2.1).map Fin.succ), x.2.1) ::
      x.2.2.2.val.map (fun (c, b) => ((complOrderEmb x.2.2.1 c.1, c.2.map (complOrderEmb x.2.2.1)), b)),
    by
      refine ⟨?_, ?_⟩
      · rw [List.map_cons, List.map_map]
        have hcomp : (Prod.fst ∘ fun p : S_mo_412727.Cycle (n - x.1.val.val) × Bool =>
            ((complOrderEmb x.2.2.1 p.1.1, p.1.2.map (complOrderEmb x.2.2.1)), p.2)) =
            (fun c : S_mo_412727.Cycle (n - x.1.val.val) =>
              (complOrderEmb x.2.2.1 c.1, c.2.map (complOrderEmb x.2.2.1))) ∘ Prod.fst := rfl
        rw [hcomp, ← List.map_map]
        exact canonical_odd_cycle_split x.2.2.1 x.2.2.2
      · intro cb hcb
        simp only [List.mem_cons, List.mem_map] at hcb
        rcases hcb with rfl | ⟨⟨c', b'⟩, hc', rfl⟩
        · simp only [List.length_map, List.length_ofFn]
          rw [add_comm]
          exact x.1.prop.add_one
        · simpa using x.2.2.2.prop.2 (c', b') hc'⟩

noncomputable def oddColouredAllSuccEquiv (n : ℕ) :
    OddColouredAll (n + 1) ≃
      Σ d : {d : Fin (n + 1) // Even d.val},
        Bool × (Fin d.val.val ↪ Fin n) × OddColouredAll (n - d.val.val) := by
  refine (Equiv.ofBijective (oddColouredAllSuccFun n) ⟨?_, ?_⟩).symm
  · rintro ⟨d₁, col₁, f₁, q₁⟩ ⟨d₂, col₂, f₂, q₂⟩ h
    have hcs := congrArg Subtype.val h
    simp only [oddColouredAllSuccFun, List.cons.injEq, Prod.mk.injEq] at hcs
    obtain ⟨⟨⟨_, hA⟩, rfl⟩, htail⟩ := hcs
    have hd : d₁ = d₂ := by
      have hlen := congrArg List.length hA
      simp only [List.length_map, List.length_ofFn] at hlen
      exact Subtype.ext (Fin.ext hlen)
    subst hd
    have hofFn : List.ofFn f₁ = List.ofFn f₂ :=
      List.map_injective_iff.mpr (Fin.succ_injective n) hA
    have hf : f₁ = f₂ := by
      ext i
      have := congrArg (fun l => l[i.val]?) hofFn
      simpa using Fin.val_eq_of_eq (by simpa using this)
    subst hf
    have hq : q₁ = q₂ := by
      apply Subtype.ext
      apply List.map_injective_iff.mpr _ htail
      rintro ⟨⟨c₁1, c₁2⟩, b₁⟩ ⟨⟨c₂1, c₂2⟩, b₂⟩ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨hc1, hc2⟩, rfl⟩
      have h1 := (complOrderEmb f₁).injective hc1
      have h2 := List.map_injective_iff.mpr (complOrderEmb f₁).injective hc2
      subst h1 h2
      rfl
    rw [hq]
  · intro q
    cases hq : q.val with
    | nil => exact absurd hq (oddColouredAll_ne_nil q)
    | cons cb cs' =>
      rcases cb with ⟨⟨a, t⟩, col⟩
      have hqcan : canonical ((a, t) :: cs'.map Prod.fst) := by
        simpa [hq] using q.prop.1
      have ha0 : a = 0 := canonical_head_zero hqcan
      subst ha0
      have ht_odd : Odd (1 + t.length) := q.prop.2 ((0, t), col) (by simp [hq])
      have ht_even : Even t.length := by
        obtain ⟨r, hr⟩ := ht_odd
        exact ⟨r, by omega⟩
      have hw_perm : (0 :: (t ++ word (cs'.map Prod.fst))).Perm (List.finRange (n + 1)) := by
        simpa [word_cons_eq] using hqcan.1
      have hnd : (0 :: (t ++ word (cs'.map Prod.fst))).Nodup :=
        hw_perm.nodup_iff.mpr (List.nodup_finRange (n + 1))
      have h0_not : (0 : Fin (n + 1)) ∉ t ++ word (cs'.map Prod.fst) :=
        (List.nodup_cons.mp hnd).1
      have hnd_tail : (t ++ word (cs'.map Prod.fst)).Nodup :=
        (List.nodup_cons.mp hnd).2
      have ht_nd : t.Nodup := (List.nodup_append.mp hnd_tail).1
      have hcs_nd : (word (cs'.map Prod.fst)).Nodup := (List.nodup_append.mp hnd_tail).2.1
      have hdisj : List.Disjoint t (word (cs'.map Prod.fst)) :=
        fun x ha hb => (List.nodup_append.mp hnd_tail).2.2 x ha x hb rfl
      have h0t : (0 : Fin (n + 1)) ∉ t := fun hm => h0_not (List.mem_append_left _ hm)
      have hlen_sum : 1 + t.length + (word (cs'.map Prod.fst)).length = n + 1 := by
        have := hw_perm.length_eq
        simp only [List.length_cons, List.length_append, List.length_finRange] at this
        omega
      let d : {d : Fin (n + 1) // Even d.val} := ⟨⟨t.length, by omega⟩, ht_even⟩
      have hd_val : d.val.val = t.length := rfl
      let f : Fin d.val.val ↪ Fin n :=
        ⟨fun i => (t[i.val]).pred (fun h => h0t (h ▸ List.getElem_mem _)), fun i j hij => by
          have h1 : t[i.val] = t[j.val] := by
            have := congrArg Fin.succ hij
            simpa using this
          exact Fin.ext (ht_nd.getElem_inj_iff.mp h1)⟩
      have ht_eq : (List.ofFn f).map Fin.succ = t := by
        apply List.ext_getElem
        · simp [d]
        · intro i hi₁ hi₂
          simp only [List.getElem_map, List.getElem_ofFn, f]
          exact Fin.succ_pred _ (fun h => h0t (h ▸ List.getElem_mem _))
      have hmem_pull : ∀ y ∈ word (cs'.map Prod.fst),
          y ≠ 0 ∧ ∀ i : Fin d.val.val, Fin.succ (f i) ≠ y := by
        intro y hy
        refine ⟨fun h => h0_not (List.mem_append_right _ (h ▸ hy)), fun i hi => ?_⟩
        have hxt : Fin.succ (f i) ∈ t := by
          rw [← ht_eq]
          exact List.mem_map.mpr ⟨f i, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩
        exact hdisj hxt (hi ▸ hy)
      let pull : ∀ y : Fin (n + 1), y ∈ word (cs'.map Prod.fst) → Fin (n - d.val.val) :=
        fun y hy => complPull f y (hmem_pull y hy).1 (hmem_pull y hy).2
      have hpull_emb : ∀ y (hy : y ∈ word (cs'.map Prod.fst)),
          complOrderEmb f (pull y hy) = y :=
        fun y hy => complOrderEmb_complPull f y (hmem_pull y hy).1 (hmem_pull y hy).2
      let q'_list : List (S_mo_412727.Cycle (n - d.val.val) × Bool) :=
        cs'.pmap (fun (p : S_mo_412727.Cycle (n + 1) × Bool) (hp : p ∈ cs') =>
          let h1 : p.1.1 ∈ word (cs'.map Prod.fst) := by
            simp only [word, List.mem_flatMap, List.mem_map]
            exact ⟨p.1, ⟨p, hp, rfl⟩, by simp⟩
          let t' : List (Fin (n - d.val.val)) :=
            p.1.2.pmap (fun y hy => pull y (by
              simp only [word, List.mem_flatMap, List.mem_map]
              exact ⟨p.1, ⟨p, hp, rfl⟩, List.mem_cons_of_mem _ hy⟩)) (fun _ h => h)
          ((pull p.1.1 h1, t'), p.2)) (fun _ h => h)
      have hmap_cs' : q'_list.map (fun (c, b) =>
          ((complOrderEmb f c.1, c.2.map (complOrderEmb f)), b)) = cs' := by
        apply List.ext_getElem
        · simp [q'_list]
        · intro i hi₁ hi₂
          simp only [List.getElem_map, List.getElem_pmap, q'_list]
          apply Prod.ext
          · apply Prod.ext
            · exact hpull_emb _ (by
                simp only [word, List.mem_flatMap, List.mem_map]
                exact ⟨cs'[i].1, ⟨cs'[i], List.getElem_mem hi₂, rfl⟩, by simp⟩)
            · apply List.ext_getElem
              · simp
              · intro j hj₁ hj₂
                simp only [List.getElem_map, List.getElem_pmap]
                exact hpull_emb _ (by
                  simp only [word, List.mem_flatMap, List.mem_map]
                  exact ⟨cs'[i].1, ⟨cs'[i], List.getElem_mem hi₂, rfl⟩,
                    List.mem_cons_of_mem _ (List.getElem_mem (by simpa using hj₁))⟩)
          · rfl
      have hw_map : (word (q'_list.map Prod.fst)).map (complOrderEmb f) = word (cs'.map Prod.fst) := by
        rw [← word_map_cycle]
        congr 1
        rw [List.map_map]
        have hcomp : ((fun c : S_mo_412727.Cycle (n - d.val.val) =>
            (complOrderEmb f c.1, c.2.map (complOrderEmb f))) ∘ Prod.fst) =
            (Prod.fst ∘ fun (p : S_mo_412727.Cycle (n - d.val.val) × Bool) =>
            ((complOrderEmb f p.1.1, p.1.2.map (complOrderEmb f)), p.2)) := rfl
        rw [hcomp, ← List.map_map, hmap_cs']
      have hw_nd : (word (q'_list.map Prod.fst)).Nodup :=
        (hw_map ▸ hcs_nd).of_map (complOrderEmb f)
      have hw_len : (word (q'_list.map Prod.fst)).length = n - d.val.val := by
        have hlen1 := congrArg List.length hw_map
        rw [List.length_map] at hlen1
        have hlen2 : (word (cs'.map Prod.fst)).length = n - d.val.val := by
          change (word (cs'.map Prod.fst)).length = n - t.length
          omega
        omega
      have hq'_can : canonical (q'_list.map Prod.fst) := by
        refine ⟨perm_of_nodup_len hw_nd hw_len, ?_, ?_⟩
        · intro c hc x hx
          have hcm : (complOrderEmb f c.1, c.2.map (complOrderEmb f)) ∈ cs'.map Prod.fst := by
            have : (fun c : S_mo_412727.Cycle (n - d.val.val) =>
                (complOrderEmb f c.1, c.2.map (complOrderEmb f))) c ∈
                (q'_list.map Prod.fst).map (fun c => (complOrderEmb f c.1, c.2.map (complOrderEmb f))) :=
              List.mem_map.mpr ⟨c, hc, rfl⟩
            rwa [List.map_map, show ((fun c : S_mo_412727.Cycle (n - d.val.val) =>
                (complOrderEmb f c.1, c.2.map (complOrderEmb f))) ∘ Prod.fst) =
                (Prod.fst ∘ fun (p : S_mo_412727.Cycle (n - d.val.val) × Bool) =>
                ((complOrderEmb f p.1.1, p.1.2.map (complOrderEmb f)), p.2)) from rfl,
              ← List.map_map, hmap_cs'] at this
          have hxm : complOrderEmb f x ∈ c.2.map (complOrderEmb f) :=
            List.mem_map.mpr ⟨x, hx, rfl⟩
          exact (complOrderEmb f).lt_iff_lt.mp (hqcan.2.1 _ (List.mem_cons_of_mem _ hcm) _ hxm)
        · have hpw_map : ((q'_list.map Prod.fst).map (fun c =>
              (complOrderEmb f c.1, c.2.map (complOrderEmb f)))).Pairwise (fun c e => c.1 < e.1) := by
            have hsub : (q'_list.map Prod.fst).map (fun c =>
                (complOrderEmb f c.1, c.2.map (complOrderEmb f))) = cs'.map Prod.fst := by
              rw [List.map_map, show ((fun c : S_mo_412727.Cycle (n - d.val.val) =>
                  (complOrderEmb f c.1, c.2.map (complOrderEmb f))) ∘ Prod.fst) =
                  (Prod.fst ∘ fun (p : S_mo_412727.Cycle (n - d.val.val) × Bool) =>
                  ((complOrderEmb f p.1.1, p.1.2.map (complOrderEmb f)), p.2)) from rfl,
                ← List.map_map, hmap_cs']
            rw [hsub]
            exact (List.pairwise_cons.mp hqcan.2.2).2
          rw [List.pairwise_map] at hpw_map
          exact hpw_map.imp (fun hlt => (complOrderEmb f).lt_iff_lt.mp hlt)
      have hq'_odd : ∀ c ∈ q'_list, Odd (1 + c.1.2.length) := by
        intro c hc
        have hm : ((complOrderEmb f c.1.1, c.1.2.map (complOrderEmb f)), c.2) ∈ cs' := by
          rw [← hmap_cs']
          exact List.mem_map.mpr ⟨c, hc, rfl⟩
        have hodd := q.prop.2 ((complOrderEmb f c.1.1, c.1.2.map (complOrderEmb f)), c.2)
          (by rw [hq]; exact List.mem_cons_of_mem _ hm)
        simpa using hodd
      refine ⟨⟨d, col, f, ⟨q'_list, hq'_can, hq'_odd⟩⟩, Subtype.ext ?_⟩
      dsimp [oddColouredAllSuccFun]
      rw [hq, ht_eq, hmap_cs']

lemma oddColouredAllSuccEquiv_symm_length {n : ℕ}
    (x : Σ d : {d : Fin (n + 1) // Even d.val},
      Bool × (Fin d.val.val ↪ Fin n) × OddColouredAll (n - d.val.val)) :
    ((oddColouredAllSuccEquiv n).symm x).val.length = 1 + x.2.2.2.val.length := by
  have hval : (oddColouredAllSuccEquiv n).symm x = oddColouredAllSuccFun n x := by
    unfold oddColouredAllSuccEquiv
    rfl
  rw [hval]
  simp only [oddColouredAllSuccFun, List.length_cons, List.length_map]
  omega

lemma R_succ (n k : ℕ) :
    R (n + 1) k = ∑ d : {d : Fin (n + 1) // Even d.val},
      n.descFactorial d.val.val * 2 * (if k = 0 then 0 else R (n - d.val.val) (k - 1)) := by
  let e1 : {q : OddColouredAll (n + 1) // q.val.length = k} ≃
      {x : (Σ d : {d : Fin (n + 1) // Even d.val},
        Bool × (Fin d.val.val ↪ Fin n) × OddColouredAll (n - d.val.val)) //
        1 + x.2.2.2.val.length = k} :=
    { toFun := fun ⟨q, hlen⟩ => ⟨oddColouredAllSuccEquiv n q, by
        have hq := oddColouredAllSuccEquiv_symm_length (oddColouredAllSuccEquiv n q)
        rw [(oddColouredAllSuccEquiv n).symm_apply_apply q] at hq
        omega⟩
      invFun := fun ⟨x, hx⟩ => ⟨(oddColouredAllSuccEquiv n).symm x, by
        rw [oddColouredAllSuccEquiv_symm_length]
        exact hx⟩
      left_inv := fun ⟨q, _⟩ => Subtype.ext ((oddColouredAllSuccEquiv n).symm_apply_apply q)
      right_inv := fun ⟨x, _⟩ => Subtype.ext ((oddColouredAllSuccEquiv n).apply_symm_apply x) }
  let e2 : {x : (Σ d : {d : Fin (n + 1) // Even d.val},
        Bool × (Fin d.val.val ↪ Fin n) × OddColouredAll (n - d.val.val)) //
        1 + x.2.2.2.val.length = k} ≃
      Σ d : {d : Fin (n + 1) // Even d.val},
        Bool × (Fin d.val.val ↪ Fin n) × {q' : OddColouredAll (n - d.val.val) // 1 + q'.val.length = k} :=
    { toFun := fun ⟨⟨d, col, f, q'⟩, hx⟩ => ⟨d, col, f, ⟨q', hx⟩⟩
      invFun := fun ⟨d, col, f, ⟨q', hx⟩⟩ => ⟨⟨d, col, f, q'⟩, hx⟩
      left_inv := fun ⟨⟨_, _, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _, ⟨_, _⟩⟩ => rfl }
  change Fintype.card {q : OddColouredAll (n + 1) // q.val.length = k} = _
  rw [Fintype.card_congr (e1.trans e2), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_fin]
  have hcard : Fintype.card {q' : OddColouredAll (n - d.val.val) // 1 + q'.val.length = k} =
      if k = 0 then 0 else R (n - d.val.val) (k - 1) := by
    by_cases hk : k = 0
    · subst hk
      simp [Fintype.card_eq_zero]
    · simp only [hk, ↓reduceIte, R]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨q', hq'⟩ => ⟨q', by omega⟩
          invFun := fun ⟨q', hq'⟩ => ⟨q', by omega⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
  rw [hcard]
  ring

lemma R_zero_left (n : ℕ) : R (n + 1) 0 = 0 := by
  rw [R_succ]
  simp

lemma R_one (k : ℕ) : R 1 k = if k = 1 then 2 else 0 := by
  rw [R_succ 0 k]
  have huniv : (Finset.univ : Finset {d : Fin 1 // Even d.val}) = {⟨0, by simp⟩} := by
    ext ⟨d, hd⟩
    simp [Subsingleton.elim d 0]
  rw [huniv, Finset.sum_singleton]
  simp only [Fin.val_zero, Nat.descFactorial_zero, Nat.sub_zero, one_mul]
  have hR0 : ∀ j, R 0 j = if j = 0 then 1 else 0 := by
    intro j
    by_cases hj : j = 0
    · subst hj
      simp only [↓reduceIte, R]
      rw [Fintype.card_eq_one_iff]
      exact ⟨⟨⟨[], by simp [canonical, word]⟩, rfl⟩, fun ⟨q, _⟩ => by
        apply Subtype.ext; apply Subtype.ext
        cases hq : q.val with
        | nil => rfl
        | cons cb _ => exact Fin.elim0 cb.1.1⟩
    · simp only [hj, ↓reduceIte, R]
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨q, hq⟩ => ?_⟩
      cases hq' : q.val with
      | nil => simp [hq'] at hq; exact hj hq.symm
      | cons cb _ => exact Fin.elim0 cb.1.1
  by_cases hk : k = 0
  · subst hk; simp
  · by_cases hk1 : k = 1
    · subst hk1; simp [hR0]
    · simp [hk, hk1, hR0, show k - 1 ≠ 0 by omega]

lemma R_two (k : ℕ) : R 2 k = if k = 2 then 4 else 0 := by
  rw [R_succ 1 k]
  have huniv : (Finset.univ : Finset {d : Fin 2 // Even d.val}) = {⟨0, by simp⟩} := by
    ext ⟨d, hd⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    fin_cases d
    · rfl
    · simp at hd
  rw [huniv, Finset.sum_singleton]
  simp only [Fin.val_zero, Nat.descFactorial_zero, Nat.sub_zero, one_mul]
  by_cases hk : k = 0
  · subst hk; simp
  · by_cases hk2 : k = 2
    · subst hk2; simp [R_one]
    · simp [hk, hk2, R_one, show k - 1 ≠ 1 by omega]

lemma R_two_step (n k : ℕ) :
    R (n + 3) k = 2 * (if k = 0 then 0 else R (n + 2) (k - 1)) +
      (n + 2) * (n + 1) * R (n + 1) k := by
  rw [R_succ (n + 2) k]
  let z : {d : Fin (n + 3) // Even d.val} := ⟨0, by simp⟩
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun d : {d : Fin (n + 3) // Even d.val} =>
      (n + 2).descFactorial d.val.val * 2 * (if k = 0 then 0 else R (n + 2 - d.val.val) (k - 1)))
    (Finset.mem_univ z)
  rw [← hsplit]
  have hz_val : (n + 2).descFactorial z.val.val * 2 *
      (if k = 0 then 0 else R (n + 2 - z.val.val) (k - 1)) =
      2 * (if k = 0 then 0 else R (n + 2) (k - 1)) := by
    simp [z, mul_comm]
  rw [hz_val]
  congr 1
  let f : {d : Fin (n + 1) // Even d.val} → {d : Fin (n + 3) // Even d.val} :=
    fun d => ⟨⟨d.val.val + 2, by omega⟩, d.prop.add (by decide)⟩
  have hf_bij : ∀ d ∈ (Finset.univ.erase z), ∃ d' ∈ Finset.univ, f d' = d := by
    rintro ⟨⟨v, hv⟩, hev⟩ hd
    have hv0 : v ≠ 0 := by
      intro h0
      apply (Finset.mem_erase.mp hd).1
      exact Subtype.ext (Fin.ext h0)
    have hv1 : v ≠ 1 := by
      intro h1
      simp [h1] at hev
    have hv2 : 2 ≤ v := by omega
    obtain ⟨r, hr⟩ := hev
    have hev' : Even (v - 2) := ⟨r - 1, by dsimp at hr; omega⟩
    exact ⟨⟨⟨v - 2, by omega⟩, hev'⟩, Finset.mem_univ _, Subtype.ext (Fin.ext (by dsimp [f]; omega))⟩
  rw [← Finset.sum_bij (s := Finset.univ) (t := Finset.univ.erase z) (fun d _ => f d)
    (fun d _ => Finset.mem_erase.mpr ⟨fun h => by
      have := congrArg (fun x => x.val.val) h
      simp [f, z] at this, Finset.mem_univ _⟩)
    (fun d₁ _ d₂ _ h => by
      have := congrArg (fun x => x.val.val) h
      simp only [f] at this
      exact Subtype.ext (Fin.ext (by omega)))
    (fun d hd => let ⟨d', hd', hfd'⟩ := hf_bij d hd; ⟨d', hd', hfd'⟩)
    (fun d _ => rfl)]
  rw [R_succ n k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hsub : n + 2 - (d.val.val + 2) = n - d.val.val := by omega
  have hdesc : (n + 2).descFactorial (d.val.val + 2) =
      (n + 2) * (n + 1) * n.descFactorial d.val.val := by
    rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ, Nat.mul_assoc]
  have hval : (f d).val.val = d.val.val + 2 := rfl
  rw [hval, hsub, hdesc]
  ring

end OddColouredDecomp

section MainBijection

lemma R_eq_two_mul_P : ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ,
    R n k = 2 * (if k = 0 then 0 else P (n - 1) (k - 1))
  | 0, hn, _ => by omega
  | 1, _, k => by
    rw [R_one]
    simp only [Nat.sub_self, P_zero]
    by_cases hk : k = 0
    · subst hk; simp
    · by_cases hk1 : k = 1
      · subst hk1; simp
      · simp [hk, hk1, show k - 1 ≠ 0 by omega]
  | 2, _, k => by
    rw [R_two]
    simp only [Nat.add_one_sub_one, P_one]
    by_cases hk : k = 0
    · subst hk; simp
    · by_cases hk2 : k = 2
      · subst hk2; simp
      · simp [hk, hk2, show k - 1 ≠ 1 by omega]
  | m + 3, _, k => by
    by_cases hk : k = 0
    · subst hk
      simp [R_zero_left]
    · rw [R_two_step m k]
      simp only [hk, ↓reduceIte]
      have ih1 := R_eq_two_mul_P (m + 2) (by omega) (k - 1)
      have ih2 := R_eq_two_mul_P (m + 1) (by omega) k
      simp only [hk, ↓reduceIte, Nat.add_sub_cancel] at ih2
      change R (m + 2) (k - 1) = 2 * (if k - 1 = 0 then 0 else P (m + 1) (k - 1 - 1)) at ih1
      rw [ih1, ih2, show m + 3 - 1 = m + 2 by omega, P_two_step m (k - 1)]
      ring

lemma card_fibers_eq (n k : ℕ) :
    Fintype.card {p : Permutations n // oddAscents 0 (word p.val) = k} =
      Fintype.card {q : OddColoured n // q.val.length = k} := by
  cases n with
  | zero =>
    by_cases hk : k = 0
    · subst hk
      have h1 : Fintype.card {p : Permutations 0 // oddAscents 0 (word p.val) = 0} = 1 := by
        rw [Fintype.card_eq_one_iff]
        exact ⟨⟨⟨[], by simp [canonical, word]⟩, by simp [word, oddAscents]⟩, fun ⟨p, _⟩ => by
          apply Subtype.ext; apply Subtype.ext
          cases hp : p.val with
          | nil => rfl
          | cons c _ => exact Fin.elim0 c.1⟩
      have h2 : Fintype.card {q : OddColoured 0 // q.val.length = 0} = 1 := by
        rw [Fintype.card_eq_one_iff]
        exact ⟨⟨⟨[], by simp [canonical, word]⟩, rfl⟩, fun ⟨q, _⟩ => by
          apply Subtype.ext; apply Subtype.ext
          cases hq : q.val with
          | nil => rfl
          | cons cb _ => exact Fin.elim0 cb.1.1⟩
      rw [h1, h2]
    · have h1 : Fintype.card {p : Permutations 0 // oddAscents 0 (word p.val) = k} = 0 := by
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨p, hp⟩ => ?_⟩
        cases hpw : p.val with
        | nil => simp [hpw, word, oddAscents] at hp; exact hk hp.symm
        | cons c _ => exact Fin.elim0 c.1
      have h2 : Fintype.card {q : OddColoured 0 // q.val.length = k} = 0 := by
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨q, hq⟩ => ?_⟩
        cases hqw : q.val with
        | nil => simp [hqw] at hq; exact hk hq.symm
        | cons cb _ => exact Fin.elim0 cb.1.1
      rw [h1, h2]
  | succ m =>
    rw [card_permutations_succ m k]
    change _ = Q (m + 1) k
    have hRQ := R_eq_two_mul_Q m k
    have hRP := R_eq_two_mul_P (m + 1) (by omega) k
    simp only [Nat.add_sub_cancel] at hRP
    omega

end MainBijection

end OMA.P_mo_412727

theorem OMA.solution : type_of% @OMA.S_mo_412727.main := by
  intro n
  have hcard : ∀ k : ℕ,
      Fintype.card {p : OMA.S_mo_412727.Permutations n //
        OMA.S_mo_412727.oddAscents 0 (OMA.S_mo_412727.word p.val) = k} =
      Fintype.card {q : OMA.S_mo_412727.OddColoured n // q.val.length = k} :=
    OMA.P_mo_412727.card_fibers_eq n
  let e1 := (Equiv.sigmaFiberEquiv
    (fun p : OMA.S_mo_412727.Permutations n =>
      OMA.S_mo_412727.oddAscents 0 (OMA.S_mo_412727.word p.val))).symm
  let e2 : (Σ k : ℕ, {p : OMA.S_mo_412727.Permutations n //
        OMA.S_mo_412727.oddAscents 0 (OMA.S_mo_412727.word p.val) = k}) ≃
      (Σ k : ℕ, {q : OMA.S_mo_412727.OddColoured n // q.val.length = k}) :=
    Equiv.sigmaCongrRight (fun k => Fintype.equivOfCardEq (hcard k))
  let e3 := Equiv.sigmaFiberEquiv
    (fun q : OMA.S_mo_412727.OddColoured n => q.val.length)
  refine ⟨e1.trans (e2.trans e3), fun p => ?_⟩
  simp only [Equiv.trans_apply, e1, e2, e3]
  have h1 : (Equiv.sigmaFiberEquiv
      (fun p : OMA.S_mo_412727.Permutations n =>
        OMA.S_mo_412727.oddAscents 0 (OMA.S_mo_412727.word p.val))).symm p =
      ⟨OMA.S_mo_412727.oddAscents 0 (OMA.S_mo_412727.word p.val), ⟨p, rfl⟩⟩ := rfl
  rw [h1]
  dsimp [Equiv.sigmaCongrRight]
  have hprop := ((Fintype.equivOfCardEq (hcard (OMA.S_mo_412727.oddAscents 0
    (OMA.S_mo_412727.word p.val)))) ⟨p, rfl⟩).prop
  exact hprop.symm
