import OMAStatements.S_mo_385740
import Mathlib

namespace OMA.S_mo_385740

private def unl0 (n : ℕ) (hn : 3 ≤ n) : Fin n := ⟨n-2, by omega⟩
private def unl1 (n : ℕ) (hn : 3 ≤ n) : Fin n := ⟨n-1, by omega⟩
private def label0 (n : ℕ) (hn : 3 ≤ n) : Fin n := ⟨0, by omega⟩

private lemma unknown_cases (n : ℕ) (hn : 3 ≤ n) (v : Fin n)
    (hv : n - 2 ≤ v.val) : v = unl0 n hn ∨ v = unl1 n hn := by
  have hval : v.val = n - 2 ∨ v.val = n - 1 := by have := v.isLt; omega
  rcases hval with h | h
  · left; apply Fin.ext; simpa [unl0] using h
  · right; apply Fin.ext; simpa [unl1] using h

private lemma perm_unknown (n : ℕ) (hn : 3 ≤ n) (σ : Fin n ≃ Fin n)
    (hfix : ∀ v : Fin n, v.val < n - 2 → σ v = v)
    (v : Fin n) (hv : n - 2 ≤ v.val) :
    n - 2 ≤ (σ v).val := by
  by_contra hnot
  have hlt : (σ v).val < n - 2 := by omega
  have hh := hfix (σ v) hlt
  have hv_eq : σ v = v := σ.injective hh
  have hv_val : (σ v).val = v.val := congrArg Fin.val hv_eq
  omega

private lemma card_adj_iff {n : ℕ} {G H : SimpleGraph (Fin n)}
    {v w : Fin n} (e : deleted G v ≃g deleted H w)
    (x y : Fin n) (hx : x ≠ v) (hy : y ≠ v) :
    G.Adj x y ↔ H.Adj (e ⟨x, hx⟩).val (e ⟨y, hy⟩).val := by
  have hh := e.map_adj_iff (v := ⟨x, hx⟩) (w := ⟨y, hy⟩)
  simpa [deleted] using hh.symm

private lemma unl_ne (n : ℕ) (hn : 3 ≤ n) : unl0 n hn ≠ unl1 n hn := by
  intro he
  have h := congrArg Fin.val he
  simp [unl0, unl1] at h
  omega

private lemma two_unknowns_unique (n : ℕ) (hn : 3 ≤ n)
    (a b c : Fin n)
    (ha : n - 2 ≤ a.val) (hb : n - 2 ≤ b.val)
    (hc : n - 2 ≤ c.val) (hab : a ≠ b) (hca : c ≠ a) : c = b := by
  rcases unknown_cases n hn a ha with rfl | rfl
  · rcases unknown_cases n hn b hb with rfl | rfl
    · exact False.elim (hab rfl)
    · rcases unknown_cases n hn c hc with rfl | rfl
      · exact False.elim (hca rfl)
      · rfl
  · rcases unknown_cases n hn b hb with rfl | rfl
    · rcases unknown_cases n hn c hc with rfl | rfl
      · rfl
      · exact False.elim (hca rfl)
    · exact False.elim (hab rfl)

private lemma card_other_image
    (n : ℕ) (hn : 3 ≤ n) (G H : SimpleGraph (Fin n))
    (σ : Fin n ≃ Fin n)
    (hfix : ∀ v : Fin n, v.val < n - 2 → σ v = v)
    (v w : Fin n) (hv : n - 2 ≤ v.val) (hw : n - 2 ≤ w.val)
    (hvw : w ≠ v)
    (e : deleted G v ≃g deleted H (σ v))
    (hcard : ∀ x : {x : Fin n // x ≠ v}, x.val.val < n - 2 → (e x).val = x.val) :
    (e ⟨w, hvw⟩).val = σ w := by
  let z : Fin n := (e ⟨w, hvw⟩).val
  have hzUnknown : n - 2 ≤ z.val := by
    by_contra hz
    have hzKnown : z.val < n - 2 := by omega
    have hzv : z ≠ v := by
      intro he
      have hvz : z.val = v.val := congrArg Fin.val he
      omega
    have hf := hcard ⟨z, hzv⟩ hzKnown
    have heq : e ⟨z, hzv⟩ = e ⟨w, hvw⟩ := by
      apply Subtype.ext
      simpa [z] using hf
    have hzw : z = w := congrArg Subtype.val (e.injective heq)
    have hval : z.val = w.val := congrArg Fin.val hzw
    omega
  have hvσ := perm_unknown n hn σ hfix v hv
  have hwσ := perm_unknown n hn σ hfix w hw
  have hσneq : σ v ≠ σ w := by
    intro he
    exact hvw (σ.injective he).symm
  have hzσv : z ≠ σ v := (e ⟨w, hvw⟩).property
  exact two_unknowns_unique n hn (σ v) (σ w) z hvσ hwσ hzUnknown hσneq hzσv

private lemma card_preserves_unknown
    (n : ℕ) (hn : 3 ≤ n) (G H : SimpleGraph (Fin n))
    (σ : Fin n ≃ Fin n)
    (hfix : ∀ v : Fin n, v.val < n - 2 → σ v = v)
    (v w : Fin n) (hw : n - 2 ≤ w.val) (hvw : w ≠ v)
    (e : deleted G v ≃g deleted H (σ v))
    (hcard : ∀ x : {x : Fin n // x ≠ v}, x.val.val < n - 2 → (e x).val = x.val) :
    n - 2 ≤ ((e ⟨w, hvw⟩).val).val := by
  let z : Fin n := (e ⟨w, hvw⟩).val
  by_contra hz
  have hzKnown : z.val < n - 2 := by omega
  have hzv : z ≠ v := by
    intro he
    by_cases hvKnown : v.val < n - 2
    · have hs : σ v = v := hfix v hvKnown
      have hzn : z ≠ σ v := (e ⟨w, hvw⟩).property
      exact hzn (by simpa [hs] using he)
    · have hval : z.val = v.val := congrArg Fin.val he
      omega
  have hf := hcard ⟨z, hzv⟩ hzKnown
  have heq : e ⟨z, hzv⟩ = e ⟨w, hvw⟩ := by
    apply Subtype.ext
    simpa [z] using hf
  have hzw : z = w := congrArg Subtype.val (e.injective heq)
  have hval : z.val = w.val := congrArg Fin.val hzw
  omega

private lemma adj_unknown_pair_equiv
    (n : ℕ) (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    (a b c d : Fin n)
    (ha : n - 2 ≤ a.val) (hb : n - 2 ≤ b.val)
    (hc : n - 2 ≤ c.val) (hd : n - 2 ≤ d.val)
    (hab : a ≠ b) (hcd : c ≠ d) :
    G.Adj a b ↔ G.Adj c d := by
  by_cases hca : c = a
  · subst c
    have hda : d ≠ a := by
      intro he
      exact hcd he.symm
    have hdb := two_unknowns_unique n hn a b d ha hb hd hab hda
    subst d
    rfl
  · have hcb := two_unknowns_unique n hn a b c ha hb hc hab hca
    subst c
    have hdb : d ≠ b := by
      intro he
      exact hcd he.symm
    have hda := two_unknowns_unique n hn b a d hb ha hd hab.symm hdb
    subst d
    exact G.adj_comm a b

private lemma known_known_adj
    (n : ℕ) (hn : 3 ≤ n) (G H : SimpleGraph (Fin n))
    (σ : Fin n ≃ Fin n)
    (hfix : ∀ v : Fin n, v.val < n - 2 → σ v = v)
    (hcards : ∀ v : Fin n, ∃ e : deleted G v ≃g deleted H (σ v),
      ∀ x : {x : Fin n // x ≠ v}, x.val.val < n - 2 → (e x).val = x.val)
    (x y : Fin n) (hx : x.val < n - 2) (hy : y.val < n - 2) :
    G.Adj x y ↔ H.Adj (σ x) (σ y) := by
  let v := unl0 n hn
  have hxv : x ≠ v := by
    intro he
    have hv : x.val = v.val := congrArg Fin.val he
    simp [v, unl0] at hv
    omega
  have hyv : y ≠ v := by
    intro he
    have hv : y.val = v.val := congrArg Fin.val he
    simp [v, unl0] at hv
    omega
  obtain ⟨e, he⟩ := hcards v
  have hh := card_adj_iff e x y hxv hyv
  have hex := he ⟨x, hxv⟩ hx
  have hey := he ⟨y, hyv⟩ hy
  have hsx := hfix x hx
  have hsy := hfix y hy
  simpa [hex, hey, hsx, hsy] using hh

private lemma unknown_known_adj
    (n : ℕ) (hn : 3 ≤ n) (G H : SimpleGraph (Fin n))
    (σ : Fin n ≃ Fin n)
    (hfix : ∀ v : Fin n, v.val < n - 2 → σ v = v)
    (hcards : ∀ v : Fin n, ∃ e : deleted G v ≃g deleted H (σ v),
      ∀ x : {x : Fin n // x ≠ v}, x.val.val < n - 2 → (e x).val = x.val)
    (x y : Fin n) (hx : n - 2 ≤ x.val) (hy : y.val < n - 2) :
    G.Adj x y ↔ H.Adj (σ x) (σ y) := by
  have hcore (v w : Fin n) (hv : n - 2 ≤ v.val)
      (hw : n - 2 ≤ w.val) (hvw : w ≠ v) :
      G.Adj w y ↔ H.Adj (σ w) (σ y) := by
    have hyv : y ≠ v := by
      intro heq
      have hval : y.val = v.val := congrArg Fin.val heq
      omega
    obtain ⟨e, he⟩ := hcards v
    have hh := card_adj_iff e w y hvw hyv
    have hwcard := card_other_image n hn G H σ hfix v w hv hw hvw e he
    have hycard := he ⟨y, hyv⟩ hy
    have hσy := hfix y hy
    simpa [hwcard, hycard, hσy] using hh
  rcases unknown_cases n hn x hx with rfl | rfl
  · apply hcore (unl1 n hn) (unl0 n hn)
    · simp [unl1] <;> omega
    · simp [unl0] <;> omega
    · exact unl_ne n hn
  · apply hcore (unl0 n hn) (unl1 n hn)
    · simp [unl0] <;> omega
    · simp [unl1] <;> omega
    · exact (unl_ne n hn).symm

private lemma unknown_unknown_adj
    (n : ℕ) (hn : 3 ≤ n) (G H : SimpleGraph (Fin n))
    (σ : Fin n ≃ Fin n)
    (hfix : ∀ v : Fin n, v.val < n - 2 → σ v = v)
    (hcards : ∀ v : Fin n, ∃ e : deleted G v ≃g deleted H (σ v),
      ∀ x : {x : Fin n // x ≠ v}, x.val.val < n - 2 → (e x).val = x.val)
    (x y : Fin n) (hx : n - 2 ≤ x.val) (hy : n - 2 ≤ y.val) :
    G.Adj x y ↔ H.Adj (σ x) (σ y) := by
  by_cases hxy : x = y
  · subst y
    simp
  let v := label0 n hn
  have hxv : x ≠ v := by
    intro heq
    have hv : x.val = v.val := congrArg Fin.val heq
    simp [v, label0] at hv
    omega
  have hyv : y ≠ v := by
    intro heq
    have hv : y.val = v.val := congrArg Fin.val heq
    simp [v, label0] at hv
    omega
  obtain ⟨e, he⟩ := hcards v
  have hh := card_adj_iff e x y hxv hyv
  have hxe := card_preserves_unknown n hn G H σ hfix v x hx hxv e he
  have hye := card_preserves_unknown n hn G H σ hfix v y hy hyv e he
  have hσx := perm_unknown n hn σ hfix x hx
  have hσy := perm_unknown n hn σ hfix y hy
  have hexy : (e ⟨x, hxv⟩).val ≠ (e ⟨y, hyv⟩).val := by
    intro h
    have heq : e ⟨x, hxv⟩ = e ⟨y, hyv⟩ := Subtype.ext h
    exact hxy (congrArg Subtype.val (e.injective heq))
  have hσxy : σ x ≠ σ y := by
    intro h
    exact hxy (σ.injective h)
  have hpair := adj_unknown_pair_equiv n hn H
    (e ⟨x, hxv⟩).val (e ⟨y, hyv⟩).val (σ x) (σ y)
    hxe hye hσx hσy hexy hσxy
  exact hh.trans hpair

end OMA.S_mo_385740


open OMA.S_mo_385740

theorem OMA.solution : type_of% @OMA.S_mo_385740.main := by
  intro n hn G H hdeck
  obtain ⟨σ, hfix, hcards⟩ := hdeck
  have hrel (x y : Fin n) : G.Adj x y ↔ H.Adj (σ x) (σ y) := by
    by_cases hx : x.val < n - 2
    · by_cases hy : y.val < n - 2
      · exact known_known_adj n hn G H σ hfix hcards x y hx hy
      · have hyu : n - 2 ≤ y.val := by omega
        have hh := unknown_known_adj n hn G H σ hfix hcards y x hyu hx
        exact (G.adj_comm x y).trans (hh.trans (H.adj_comm (σ y) (σ x)))
    · have hxu : n - 2 ≤ x.val := by omega
      by_cases hy : y.val < n - 2
      · exact unknown_known_adj n hn G H σ hfix hcards x y hxu hy
      · have hyu : n - 2 ≤ y.val := by omega
        exact unknown_unknown_adj n hn G H σ hfix hcards x y hxu hyu
  let e : G ≃g H := RelIso.mk σ (by
    intro x y
    exact (hrel x y).symm)
  refine ⟨e, ?_⟩
  intro v hv
  exact hfix v hv
