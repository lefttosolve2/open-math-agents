import OMAStatements.S_mo_336535
import Mathlib

/-!
# mo-336535: unions of `d` common partial transversals

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/336535

Proof. A set `S` is a partial transversal of `F` iff there is a map `g : E → Option ι`,
injective on `S`, with `g s = some i` and `s ∈ F i` for each `s ∈ S`.

(⇒) Give each `s ∈ S` one `k` with `s ∈ X k` and send it to copy `k` of both families.

(⇐) Each `s ∈ S` gets an `A`-index `a s` and a `B`-index `b s`; every fibre of `a` and of `b`
has at most `d` elements. This is a bipartite multigraph with edge set `S` and maximum degree
at most `d`, so by König's edge-colouring theorem it has a proper `d`-edge-colouring; the
colour classes are `d` common partial transversals with union `S`.

König's edge-colouring theorem (D. König, 1916) is proved here directly, by induction on the
edge set with the classical alternating-chain recolouring: if the new edge `e` misses colour
`α` at its `A`-end and `β` at its `B`-end, swap `α`/`β` along the chain starting at the
`B`-end; afterwards both ends miss `α`.
-/

namespace OMA.P336535

variable {E U V : Type*}

/-- The `α`/`β` alternating chain starting at the `B`-vertex `v`. -/
inductive Chain (a : E → U) (b : E → V) (c : E → ℕ) (S : Finset E) (α β : ℕ) (v : V) :
    E → Prop
  | init (e : E) : e ∈ S → c e = α → b e = v → Chain a b c S α β v e
  | stepA (e e' : E) : Chain a b c S α β v e → e' ∈ S → c e = α → c e' = β → a e = a e' →
      Chain a b c S α β v e'
  | stepB (e e' : E) : Chain a b c S α β v e → e' ∈ S → c e = β → c e' = α → b e = b e' →
      Chain a b c S α β v e'

lemma chain_mem {a : E → U} {b : E → V} {c : E → ℕ} {S : Finset E} {α β : ℕ} {v : V} {x : E}
    (h : Chain a b c S α β v x) : x ∈ S := by
  cases h with
  | init _ h1 _ _ => exact h1
  | stepA _ _ _ h1 _ _ _ => exact h1
  | stepB _ _ _ h1 _ _ _ => exact h1

lemma chain_col {a : E → U} {b : E → V} {c : E → ℕ} {S : Finset E} {α β : ℕ} {v : V} {x : E}
    (h : Chain a b c S α β v x) : c x = α ∨ c x = β := by
  cases h with
  | init _ _ h1 _ => exact Or.inl h1
  | stepA _ _ _ _ _ h1 _ => exact Or.inr h1
  | stepB _ _ _ _ _ h1 _ => exact Or.inl h1

lemma chain_beta {a : E → U} {b : E → V} {c : E → ℕ} {S : Finset E} {α β : ℕ} {v : V} {x : E}
    (hne : α ≠ β) (h : Chain a b c S α β v x) (hx : c x = β) :
    ∃ y, Chain a b c S α β v y ∧ c y = α ∧ a y = a x := by
  cases h with
  | init _ _ h1 _ => exact absurd (h1.symm.trans hx) hne
  | stepA y _ hy _ h1 _ h2 => exact ⟨y, hy, h1, h2⟩
  | stepB _ _ _ _ _ h1 _ => exact absurd (h1.symm.trans hx) hne

lemma chain_alpha {a : E → U} {b : E → V} {c : E → ℕ} {S : Finset E} {α β : ℕ} {v : V} {x : E}
    (hne : α ≠ β) (h : Chain a b c S α β v x) (hx : c x = α) :
    b x = v ∨ ∃ y, Chain a b c S α β v y ∧ c y = β ∧ b y = b x := by
  cases h with
  | init _ _ _ h1 => exact Or.inl h1
  | stepA _ _ _ _ _ h1 _ => exact absurd (hx.symm.trans h1) hne
  | stepB y _ hy _ h1 _ h2 => exact Or.inr ⟨y, hy, h1, h2⟩

/-- Recolouring: if `u` misses `α` and `v` misses `β`, there is a proper colouring in which
both miss `α`. -/
lemma recolor (a : E → U) (b : E → V) (c : E → ℕ) (S : Finset E) (d : ℕ)
    (hc : ∀ s ∈ S, c s < d)
    (hA : ∀ s ∈ S, ∀ t ∈ S, a s = a t → c s = c t → s = t)
    (hB : ∀ s ∈ S, ∀ t ∈ S, b s = b t → c s = c t → s = t)
    (u : U) (v : V) (α β : ℕ) (hα : α < d) (hβ : β < d)
    (hu : ∀ s ∈ S, a s = u → c s ≠ α) (hv : ∀ s ∈ S, b s = v → c s ≠ β) :
    ∃ c' : E → ℕ, (∀ s ∈ S, c' s < d) ∧
      (∀ s ∈ S, ∀ t ∈ S, a s = a t → c' s = c' t → s = t) ∧
      (∀ s ∈ S, ∀ t ∈ S, b s = b t → c' s = c' t → s = t) ∧
      (∀ s ∈ S, a s = u → c' s ≠ α) ∧ (∀ s ∈ S, b s = v → c' s ≠ α) := by
  classical
  by_cases hne : α = β
  · subst hne
    exact ⟨c, hc, hA, hB, hu, hv⟩
  let P : E → Prop := Chain a b c S α β v
  let c' : E → ℕ := fun x => if P x then (if c x = α then β else α) else c x
  have hP1 : ∀ x, P x → c x = α → c' x = β := by
    intro x hx h; simp only [c', if_pos hx, if_pos h]
  have hP2 : ∀ x, P x → c x = β → c' x = α := by
    intro x hx h
    have : c x ≠ α := fun h' => hne (h'.symm.trans h)
    simp only [c', if_pos hx, if_neg this]
  have hP3 : ∀ x, ¬ P x → c' x = c x := by
    intro x hx; simp only [c', if_neg hx]
  -- the mixed cases are impossible
  have mixA : ∀ s ∈ S, ∀ t ∈ S, a s = a t → c' s = c' t → P s → P t := by
    intro s hs t ht hst hcc hPs
    by_contra hPt
    rw [hP3 t hPt] at hcc
    rcases chain_col hPs with h | h
    · rw [hP1 s hPs h] at hcc
      exact hPt (Chain.stepA s t hPs ht h hcc.symm hst)
    · rw [hP2 s hPs h] at hcc
      obtain ⟨y, hy, hyc, hya⟩ := chain_beta hne hPs h
      have : y = t := hA y (chain_mem hy) t ht (hya.trans hst) (hyc.trans hcc)
      exact hPt (this ▸ hy)
  have mixB : ∀ s ∈ S, ∀ t ∈ S, b s = b t → c' s = c' t → P s → P t := by
    intro s hs t ht hst hcc hPs
    by_contra hPt
    rw [hP3 t hPt] at hcc
    rcases chain_col hPs with h | h
    · rw [hP1 s hPs h] at hcc
      rcases chain_alpha hne hPs h with h0 | ⟨y, hy, hyc, hyb⟩
      · exact hv t ht (hst.symm.trans h0) hcc.symm
      · have : y = t := hB y (chain_mem hy) t ht (hyb.trans hst) (hyc.trans hcc)
        exact hPt (this ▸ hy)
    · rw [hP2 s hPs h] at hcc
      exact hPt (Chain.stepB s t hPs ht h hcc.symm hst)
  have same : ∀ s t, P s → P t → c' s = c' t → c s = c t := by
    intro s t hPs hPt hcc
    rcases chain_col hPs with h | h <;> rcases chain_col hPt with h' | h'
    · exact h.trans h'.symm
    · rw [hP1 s hPs h, hP2 t hPt h'] at hcc; exact absurd hcc.symm hne
    · rw [hP2 s hPs h, hP1 t hPt h'] at hcc; exact absurd hcc hne
    · exact h.trans h'.symm
  refine ⟨c', ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    by_cases hPs : P s
    · rcases chain_col hPs with h | h
      · rw [hP1 s hPs h]; exact hβ
      · rw [hP2 s hPs h]; exact hα
    · rw [hP3 s hPs]; exact hc s hs
  · intro s hs t ht hst hcc
    by_cases hPs : P s
    · have hPt := mixA s hs t ht hst hcc hPs
      exact hA s hs t ht hst (same s t hPs hPt hcc)
    · have hPt : ¬ P t := fun hPt => hPs (mixA t ht s hs hst.symm hcc.symm hPt)
      rw [hP3 s hPs, hP3 t hPt] at hcc
      exact hA s hs t ht hst hcc
  · intro s hs t ht hst hcc
    by_cases hPs : P s
    · have hPt := mixB s hs t ht hst hcc hPs
      exact hB s hs t ht hst (same s t hPs hPt hcc)
    · have hPt : ¬ P t := fun hPt => hPs (mixB t ht s hs hst.symm hcc.symm hPt)
      rw [hP3 s hPs, hP3 t hPt] at hcc
      exact hB s hs t ht hst hcc
  · intro s hs hsu hcs
    by_cases hPs : P s
    · rcases chain_col hPs with h | h
      · rw [hP1 s hPs h] at hcs; exact hne hcs.symm
      · obtain ⟨y, hy, hyc, hya⟩ := chain_beta hne hPs h
        exact hu y (chain_mem hy) (hya.trans hsu) hyc
    · rw [hP3 s hPs] at hcs
      exact hu s hs hsu hcs
  · intro s hs hsv hcs
    by_cases hPs : P s
    · rcases chain_col hPs with h | h
      · rw [hP1 s hPs h] at hcs; exact hne hcs.symm
      · exact hv s hs hsv h
    · rw [hP3 s hPs] at hcs
      exact hPs (Chain.init s hs hcs hsv)

/-- A vertex whose fibre (including the new edge `e`) has at most `d` edges misses a colour. -/
lemma missing {W : Type*} [DecidableEq E] [DecidableEq W] (f : E → W) (c : E → ℕ)
    (S : Finset E) (e : E) (he : e ∉ S) (d : ℕ)
    (h : ((insert e S).filter (fun s => f s = f e)).card ≤ d) :
    ∃ α, α < d ∧ ∀ s ∈ S, f s = f e → c s ≠ α := by
  have h1 : (insert e S).filter (fun s => f s = f e) =
      insert e (S.filter (fun s => f s = f e)) := by
    rw [Finset.filter_insert, if_pos rfl]
  have h2 : e ∉ S.filter (fun s => f s = f e) := fun h' => he (Finset.mem_filter.1 h').1
  rw [h1, Finset.card_insert_of_notMem h2] at h
  have h3 : ((S.filter (fun s => f s = f e)).image c).card < (Finset.range d).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt Finset.card_image_le (Nat.lt_of_succ_le h)
  obtain ⟨α, hα, hα'⟩ := Finset.exists_mem_notMem_of_card_lt_card h3
  refine ⟨α, Finset.mem_range.1 hα, ?_⟩
  intro s hs hfs hcs
  exact hα' (Finset.mem_image.2 ⟨s, Finset.mem_filter.2 ⟨hs, hfs⟩, hcs⟩)

/-- König's edge-colouring theorem for bipartite multigraphs, with edge set `S` and
endpoint maps `a`, `b`. -/
theorem konig [DecidableEq E] [DecidableEq U] [DecidableEq V] (d : ℕ) (a : E → U) (b : E → V)
    (S : Finset E)
    (ha : ∀ u, (S.filter (fun s => a s = u)).card ≤ d)
    (hb : ∀ v, (S.filter (fun s => b s = v)).card ≤ d) :
    ∃ c : E → ℕ, (∀ s ∈ S, c s < d) ∧
      (∀ s ∈ S, ∀ t ∈ S, a s = a t → c s = c t → s = t) ∧
      (∀ s ∈ S, ∀ t ∈ S, b s = b t → c s = c t → s = t) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | insert e S he ih =>
    have ha' : ∀ u, (S.filter (fun s => a s = u)).card ≤ d := fun u =>
      le_trans (Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.subset_insert e S))) (ha u)
    have hb' : ∀ v, (S.filter (fun s => b s = v)).card ≤ d := fun v =>
      le_trans (Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.subset_insert e S))) (hb v)
    obtain ⟨c, hc, hA, hB⟩ := ih ha' hb'
    obtain ⟨α, hα, hu⟩ := missing a c S e he d (ha (a e))
    obtain ⟨β, hβ, hv⟩ := missing b c S e he d (hb (b e))
    obtain ⟨c', hc', hA', hB', hu', hv'⟩ :=
      recolor a b c S d hc hA hB (a e) (b e) α β hα hβ hu hv
    have hne : ∀ s ∈ S, s ≠ e := fun s hs h => he (h ▸ hs)
    refine ⟨Function.update c' e α, ?_, ?_, ?_⟩
    · intro s hs
      rcases Finset.mem_insert.1 hs with rfl | hs
      · rw [Function.update_self]; exact hα
      · rw [Function.update_of_ne (hne s hs)]; exact hc' s hs
    · intro s hs t ht hst hcc
      rcases Finset.mem_insert.1 hs with hse | hs' <;>
        rcases Finset.mem_insert.1 ht with hte | ht'
      · rw [hse, hte]
      · subst hse
        rw [Function.update_self, Function.update_of_ne (hne t ht')] at hcc
        exact absurd hcc.symm (hu' t ht' hst.symm)
      · subst hte
        rw [Function.update_self, Function.update_of_ne (hne s hs')] at hcc
        exact absurd hcc (hu' s hs' hst)
      · rw [Function.update_of_ne (hne s hs'), Function.update_of_ne (hne t ht')] at hcc
        exact hA' s hs' t ht' hst hcc
    · intro s hs t ht hst hcc
      rcases Finset.mem_insert.1 hs with hse | hs' <;>
        rcases Finset.mem_insert.1 ht with hte | ht'
      · rw [hse, hte]
      · subst hse
        rw [Function.update_self, Function.update_of_ne (hne t ht')] at hcc
        exact absurd hcc.symm (hv' t ht' hst.symm)
      · subst hte
        rw [Function.update_self, Function.update_of_ne (hne s hs')] at hcc
        exact absurd hcc (hv' s hs' hst)
      · rw [Function.update_of_ne (hne s hs'), Function.update_of_ne (hne t ht')] at hcc
        exact hB' s hs' t ht' hst hcc

open OMA.S_mo_336535 in
/-- Partial transversals via an index map that is injective on `S`. -/
lemma pt_iff {ι : Type*} [DecidableEq E] (F : ι → Finset E) (S : Finset E) :
    IsPartialTransversal F S ↔
      ∃ g : E → Option ι, Set.InjOn g S ∧ ∀ s ∈ S, ∃ i, g s = some i ∧ s ∈ F i := by
  classical
  constructor
  · rintro ⟨I, f, hf, hmem, rfl⟩
    have h : ∀ s : E, ∃ p : Option ι, s ∈ I.attach.image f → ∃ i : I, p = some i.1 ∧ f i = s := by
      intro s
      by_cases hs : s ∈ I.attach.image f
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hs
        exact ⟨some i.1, fun _ => ⟨i, rfl, hi⟩⟩
      · exact ⟨none, fun h => absurd h hs⟩
    choose g hg using h
    refine ⟨g, ?_, ?_⟩
    · intro s hs t ht hst
      obtain ⟨i, hi, his⟩ := hg s hs
      obtain ⟨j, hj, hjt⟩ := hg t ht
      have : i = j := Subtype.ext (Option.some.inj (hi.symm.trans (hst.trans hj)))
      rw [← his, ← hjt, this]
    · intro s hs
      obtain ⟨i, hi, his⟩ := hg s hs
      exact ⟨i.1, hi, his ▸ hmem i⟩
  · rintro ⟨g, hinj, hg⟩
    let I : Finset ι := S.biUnion (fun s => (g s).toFinset)
    have hI : ∀ i : I, ∃ s, s ∈ S ∧ g s = some i.1 := by
      intro i
      obtain ⟨s, hs, hi⟩ := Finset.mem_biUnion.1 i.2
      exact ⟨s, hs, Option.mem_toFinset.1 hi⟩
    choose f hfS hfg using hI
    refine ⟨I, f, ?_, ?_, ?_⟩
    · intro i j hij
      apply Subtype.ext
      have := (hfg i).symm.trans ((congrArg g hij).trans (hfg j))
      exact Option.some.inj this
    · intro i
      obtain ⟨i', hi', hmem⟩ := hg (f i) (hfS i)
      have : i' = i.1 := Option.some.inj (hi'.symm.trans (hfg i))
      exact this ▸ hmem
    · ext x
      constructor
      · intro hx
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hx
        exact hi ▸ hfS i
      · intro hx
        obtain ⟨i0, hi0, -⟩ := hg x hx
        have hmem : i0 ∈ I :=
          Finset.mem_biUnion.2 ⟨x, hx, Option.mem_toFinset.2 hi0⟩
        refine Finset.mem_image.2 ⟨⟨i0, hmem⟩, Finset.mem_attach _ _, ?_⟩
        exact hinj (hfS ⟨i0, hmem⟩) hx ((hfg ⟨i0, hmem⟩).trans hi0.symm)

open OMA.S_mo_336535 in
/-- One side of (⇒): assemble the index maps of the `X k` into one for the repeated family. -/
lemma forward_side {ι : Type*} [DecidableEq E] (d : ℕ) (F : ι → Finset E)
    (X : Fin d → Finset E) (k : E → Option (Fin d))
    (hk : ∀ s ∈ Finset.univ.biUnion X, ∃ j, k s = some j ∧ s ∈ X j)
    (h : ∀ j, IsPartialTransversal F (X j)) :
    IsPartialTransversal (repeatFamily d F) (Finset.univ.biUnion X) := by
  classical
  have h' := fun j => (pt_iff F (X j)).1 (h j)
  choose gF hinj hmem using h'
  rw [pt_iff]
  have hex : ∀ s : E, ∃ p : Option (ι × Fin d), s ∈ Finset.univ.biUnion X →
      ∃ i j, p = some (i, j) ∧ k s = some j ∧ s ∈ X j ∧ gF j s = some i ∧ s ∈ F i := by
    intro s
    by_cases hs : s ∈ Finset.univ.biUnion X
    · obtain ⟨j, hj, hsj⟩ := hk s hs
      obtain ⟨i, hi, hsi⟩ := hmem j s hsj
      exact ⟨some (i, j), fun _ => ⟨i, j, rfl, hj, hsj, hi, hsi⟩⟩
    · exact ⟨none, fun h => absurd h hs⟩
  choose g hg using hex
  refine ⟨g, ?_, ?_⟩
  · intro s hs t ht hst
    obtain ⟨i, j, hp, -, hsj, hi, -⟩ := hg s hs
    obtain ⟨i', j', hp', -, htj, hi', -⟩ := hg t ht
    have hpp : (i, j) = (i', j') := Option.some.inj (hp.symm.trans (hst.trans hp'))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpp
    exact hinj j hsj htj (hi.trans hi'.symm)
  · intro s hs
    obtain ⟨i, j, hp, -, -, -, hsi⟩ := hg s hs
    exact ⟨(i, j), hp, hsi⟩

open OMA.S_mo_336535 in
/-- Fibres of the first-coordinate index map have at most `d` elements. -/
lemma fibre_le {ι : Type*} [DecidableEq E] [DecidableEq ι] (d : ℕ) (S : Finset E)
    (g : E → Option (ι × Fin d)) (hinj : Set.InjOn g S)
    (hg : ∀ s ∈ S, ∃ p, g s = some p) (u : Option ι) :
    (S.filter (fun s => (g s).map Prod.fst = u)).card ≤ d := by
  classical
  have key : (S.filter (fun s => (g s).map Prod.fst = u)).card ≤
      ((Finset.univ : Finset (Fin d)).image some).card := by
    apply Finset.card_le_card_of_injOn (fun s => (g s).map Prod.snd)
    · intro s hs
      obtain ⟨hs, -⟩ := Finset.mem_filter.1 hs
      obtain ⟨p, hp⟩ := hg s hs
      simp [hp]
    · intro s hs t ht hst
      obtain ⟨hs, hsu⟩ := Finset.mem_filter.1 hs
      obtain ⟨ht, htu⟩ := Finset.mem_filter.1 ht
      obtain ⟨p, hp⟩ := hg s hs
      obtain ⟨q, hq⟩ := hg t ht
      apply hinj hs ht
      have h1 : p.1 = q.1 := by
        have := hsu.trans htu.symm
        simpa [hp, hq] using this
      have h2 : p.2 = q.2 := by
        simpa [hp, hq] using hst
      rw [hp, hq, Prod.ext h1 h2]
  refine le_trans key (le_trans Finset.card_image_le ?_)
  simp

open OMA.S_mo_336535 in
theorem main' {E : Type} [DecidableEq E] {d m n : ℕ}
    (A : Fin m → Finset E) (B : Fin n → Finset E) (S : Finset E) :
    IsUnionOfCommonPartialTransversals d A B S ↔
      IsCommonPartialTransversal (repeatFamily d A) (repeatFamily d B) S := by
  classical
  constructor
  · rintro ⟨X, hX, rfl⟩
    have hk : ∀ s : E, ∃ p : Option (Fin d), s ∈ Finset.univ.biUnion X →
        ∃ j, p = some j ∧ s ∈ X j := by
      intro s
      by_cases hs : s ∈ Finset.univ.biUnion X
      · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hs
        exact ⟨some j, fun _ => ⟨j, rfl, hj⟩⟩
      · exact ⟨none, fun h => absurd h hs⟩
    choose k hk using hk
    exact ⟨forward_side d A X k hk (fun j => (hX j).1),
      forward_side d B X k hk (fun j => (hX j).2)⟩
  · rintro ⟨hA, hB⟩
    obtain ⟨gA, hAinj, hAmem⟩ := (pt_iff _ S).1 hA
    obtain ⟨gB, hBinj, hBmem⟩ := (pt_iff _ S).1 hB
    let a : E → Option (Fin m) := fun s => (gA s).map Prod.fst
    let b : E → Option (Fin n) := fun s => (gB s).map Prod.fst
    obtain ⟨c, hc, hcA, hcB⟩ := konig d a b S
      (fibre_le d S gA hAinj (fun s hs => (hAmem s hs).imp fun _ h => h.1))
      (fibre_le d S gB hBinj (fun s hs => (hBmem s hs).imp fun _ h => h.1))
    refine ⟨fun k => S.filter (fun s => c s = k.1), ?_, ?_⟩
    · intro k
      constructor
      · rw [pt_iff]
        refine ⟨a, ?_, ?_⟩
        · intro s hs t ht hst
          obtain ⟨hs, hsk⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hs)
          obtain ⟨ht, htk⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
          exact hcA s hs t ht hst (hsk.trans htk.symm)
        · intro s hs
          obtain ⟨hs, -⟩ := Finset.mem_filter.1 hs
          obtain ⟨p, hp, hsp⟩ := hAmem s hs
          exact ⟨p.1, by simp [a, hp], hsp⟩
      · rw [pt_iff]
        refine ⟨b, ?_, ?_⟩
        · intro s hs t ht hst
          obtain ⟨hs, hsk⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hs)
          obtain ⟨ht, htk⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
          exact hcB s hs t ht hst (hsk.trans htk.symm)
        · intro s hs
          obtain ⟨hs, -⟩ := Finset.mem_filter.1 hs
          obtain ⟨p, hp, hsp⟩ := hBmem s hs
          exact ⟨p.1, by simp [b, hp], hsp⟩
    · ext s
      constructor
      · intro hs
        obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hs
        exact (Finset.mem_filter.1 hk).1
      · intro hs
        exact Finset.mem_biUnion.2 ⟨⟨c s, hc s hs⟩, Finset.mem_univ _, Finset.mem_filter.2 ⟨hs, rfl⟩⟩

end OMA.P336535

theorem OMA.solution : type_of% @OMA.S_mo_336535.main := OMA.P336535.main'
