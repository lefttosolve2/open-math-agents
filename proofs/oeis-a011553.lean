import OMAStatements.S_oeis_a011553
import Mathlib

namespace OMA.P_oeis_a011553

open OMA.S_oeis_a011553

/-!
## Part 1: Standard Young tableaux of 3-row shape `(a, b, c)` and the hook-length formula
-/

private def InShape (a b c : ℕ) (p : Fin 3 × ℕ) : Prop :=
  if p.1.val = 0 then p.2 < a else if p.1.val = 1 then p.2 < b else p.2 < c

private instance (a b c : ℕ) : DecidablePred (InShape a b c) := fun p => by
  unfold InShape; infer_instance

private def Cell3 (a b c : ℕ) : Finset (Fin 3 × ℕ) :=
  ((Finset.univ : Finset (Fin 3)) ×ˢ Finset.range (max a (max b c))).filter (InShape a b c)

private lemma mem_Cell3 {a b c : ℕ} {p : Fin 3 × ℕ} :
    p ∈ Cell3 a b c ↔ InShape a b c p := by
  unfold Cell3
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro hp
    refine ⟨⟨Finset.mem_univ _, ?_⟩, hp⟩
    unfold InShape at hp
    split_ifs at hp <;> omega

private lemma card_Cell3 (a b c : ℕ) : (Cell3 a b c).card = a + b + c := by
  let S0 : Finset (Fin 3 × ℕ) := (Finset.range a).image (fun j => ((0 : Fin 3), j))
  let S1 : Finset (Fin 3 × ℕ) := (Finset.range b).image (fun j => ((1 : Fin 3), j))
  let S2 : Finset (Fin 3 × ℕ) := (Finset.range c).image (fun j => ((2 : Fin 3), j))
  have hEq : Cell3 a b c = S0 ∪ S1 ∪ S2 := by
    ext ⟨r, j⟩
    rw [mem_Cell3, Finset.mem_union, Finset.mem_union]
    simp only [S0, S1, S2, Finset.mem_image, Finset.mem_range, Prod.mk.injEq, InShape]
    fin_cases r <;> simp
  have h01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro p h0 h1
    simp only [S0, S1, Finset.mem_image] at h0 h1
    rcases h0 with ⟨_, _, rfl⟩
    rcases h1 with ⟨_, _, h⟩
    have := congrArg Prod.fst h; simp at this
  have h012 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]
    intro p h01p h2
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_image] at h01p h2
    rcases h2 with ⟨_, _, rfl⟩
    rcases h01p with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> (have := congrArg Prod.fst h; simp at this)
  have hc0 : S0.card = a := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
  have hc1 : S1.card = b := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
  have hc2 : S2.card = c := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
  rw [hEq, Finset.card_union_of_disjoint h012, Finset.card_union_of_disjoint h01, hc0, hc1, hc2]

private def IsSYTShape (a b c : ℕ) (f : Cell3 a b c → Fin (a + b + c)) : Prop :=
  Function.Bijective f ∧
  (∀ p q : Cell3 a b c, p.1.1 = q.1.1 → p.1.2 < q.1.2 → f p < f q) ∧
  (∀ p q : Cell3 a b c, p.1.1 < q.1.1 → p.1.2 = q.1.2 → f p < f q)

private noncomputable def f3 (a b c : ℕ) : ℕ := by
  classical
  exact Fintype.card {f : Cell3 a b c → Fin (a + b + c) // IsSYTShape a b c f}

private lemma f3_zero : f3 0 0 0 = 1 := by
  classical
  unfold f3
  have hfalse : ∀ p : Cell3 0 0 0, False := fun p => by
    have h := mem_Cell3.mp p.2; unfold InShape at h; split_ifs at h <;> omega
  haveI : Unique {f : Cell3 0 0 0 → Fin (0 + 0 + 0) // IsSYTShape 0 0 0 f} :=
    { default := ⟨fun p => False.elim (hfalse p),
        ⟨⟨fun p => False.elim (hfalse p), fun y => Fin.elim0 y⟩,
         fun p => False.elim (hfalse p),
         fun p => False.elim (hfalse p)⟩⟩
      uniq := fun ⟨f, _⟩ => Subtype.ext (funext fun p => False.elim (hfalse p)) }
  exact Fintype.card_unique

open Classical in
/-- Removing a single outer corner `p0` from `Cell3 a b c` to get `Cell3 a' b' c'` gives a bijection
between SYTs of shape `(a, b, c)` placing the maximum value at `p0` and SYTs of shape `(a', b', c')`. -/
private lemma card_syt_corner {a b c a' b' c' : ℕ} (p0 : Fin 3 × ℕ)
    (hp0 : p0 ∈ Cell3 a b c)
    (hsum : a' + b' + c' + 1 = a + b + c)
    (hsub : Cell3 a' b' c' = (Cell3 a b c).erase p0)
    (hmax_r : ∀ q ∈ Cell3 a b c, q.1 = p0.1 → q.2 ≤ p0.2)
    (hmax_c : ∀ q ∈ Cell3 a b c, q.2 = p0.2 → q.1 ≤ p0.1) :
    Fintype.card {f : Cell3 a b c → Fin (a + b + c) //
      IsSYTShape a b c f ∧ f ⟨p0, hp0⟩ = ⟨a + b + c - 1, by omega⟩} = f3 a' b' c' := by
  unfold f3
  have hmem_sub : ∀ q : Cell3 a' b' c', q.1 ∈ Cell3 a b c ∧ q.1 ≠ p0 := fun ⟨x, hx⟩ => by
    rw [hsub, Finset.mem_erase] at hx; exact ⟨hx.2, hx.1⟩
  let toFun : {f : Cell3 a b c → Fin (a + b + c) // IsSYTShape a b c f ∧ f ⟨p0, hp0⟩ = ⟨a + b + c - 1, by omega⟩} →
      {g : Cell3 a' b' c' → Fin (a' + b' + c') // IsSYTShape a' b' c' g} := fun ⟨f, hf, hfp0⟩ =>
    ⟨fun q => ⟨(f ⟨q.1, (hmem_sub q).1⟩).val, by
        have hlt := (f ⟨q.1, (hmem_sub q).1⟩).isLt
        have hne : f ⟨q.1, (hmem_sub q).1⟩ ≠ f ⟨p0, hp0⟩ := fun h => (hmem_sub q).2 (congrArg Subtype.val (hf.1.1 h))
        have hval : (f ⟨q.1, (hmem_sub q).1⟩).val ≠ a + b + c - 1 := fun h => hne (Fin.ext (by rw [hfp0]; exact h))
        omega⟩,
      ⟨⟨fun q1 q2 h => by
          apply Subtype.ext
          have hv := congrArg Fin.val h; dsimp only at hv
          exact congrArg (Subtype.val : Cell3 a b c → Fin 3 × ℕ) (hf.1.1 (Fin.ext hv)),
        fun y => by
          obtain ⟨q, hq⟩ := hf.1.2 ⟨y.val, by omega⟩
          have hne : q.1 ≠ p0 := by
            intro heq
            have hqeq : q = ⟨p0, hp0⟩ := Subtype.ext heq
            rw [hqeq, hfp0] at hq
            have hv := congrArg Fin.val hq; dsimp only at hv; omega
          have hqmem : q.1 ∈ Cell3 a' b' c' := by rw [hsub]; exact Finset.mem_erase.mpr ⟨hne, q.2⟩
          refine ⟨⟨q.1, hqmem⟩, Fin.ext ?_⟩
          dsimp only; exact congrArg Fin.val hq⟩,
       fun q1 q2 hr hc => hf.2.1 ⟨q1.1, (hmem_sub q1).1⟩ ⟨q2.1, (hmem_sub q2).1⟩ hr hc,
       fun q1 q2 hr hc => hf.2.2 ⟨q1.1, (hmem_sub q1).1⟩ ⟨q2.1, (hmem_sub q2).1⟩ hr hc⟩⟩
  let invFun : {g : Cell3 a' b' c' → Fin (a' + b' + c') // IsSYTShape a' b' c' g} →
      {f : Cell3 a b c → Fin (a + b + c) // IsSYTShape a b c f ∧ f ⟨p0, hp0⟩ = ⟨a + b + c - 1, by omega⟩} :=
    fun ⟨g, hg⟩ =>
    ⟨fun p => if h : p.1 = p0 then ⟨a + b + c - 1, by omega⟩
      else ⟨(g ⟨p.1, by rw [hsub]; exact Finset.mem_erase.mpr ⟨h, p.2⟩⟩).val, by
        have := (g ⟨p.1, by rw [hsub]; exact Finset.mem_erase.mpr ⟨h, p.2⟩⟩).isLt; omega⟩,
      ⟨⟨⟨fun p1 p2 heq => by
          by_cases h1 : p1.1 = p0 <;> by_cases h2 : p2.1 = p0
          · exact Subtype.ext (h1.trans h2.symm)
          · exfalso
            simp only [h1, h2, ↓reduceDIte] at heq
            have hv := congrArg Fin.val heq; dsimp only at hv
            have := (g ⟨p2.1, by rw [hsub]; exact Finset.mem_erase.mpr ⟨h2, p2.2⟩⟩).isLt; omega
          · exfalso
            simp only [h1, h2, ↓reduceDIte] at heq
            have hv := congrArg Fin.val heq; dsimp only at hv
            have := (g ⟨p1.1, by rw [hsub]; exact Finset.mem_erase.mpr ⟨h1, p1.2⟩⟩).isLt; omega
          · simp only [h1, h2, ↓reduceDIte] at heq
            have hv := congrArg Fin.val heq; dsimp only at hv
            exact Subtype.ext (congrArg (Subtype.val : Cell3 a' b' c' → Fin 3 × ℕ) (hg.1.1 (Fin.ext hv))),
        fun y => by
          by_cases hy : y.val = a + b + c - 1
          · exact ⟨⟨p0, hp0⟩, by simp [Fin.ext_iff, hy]⟩
          · obtain ⟨q, hq⟩ := hg.1.2 ⟨y.val, by omega⟩
            refine ⟨⟨q.1, (hmem_sub q).1⟩, ?_⟩
            simp only [(hmem_sub q).2, ↓reduceDIte]
            exact Fin.ext (by dsimp only; exact congrArg Fin.val hq)⟩,
       fun p1 p2 hr hc => by
          by_cases h1 : p1.1 = p0
          · exfalso; have := hmax_r p2.1 p2.2 (hr.symm.trans (congrArg Prod.fst h1)); rw [h1] at hc; omega
          · by_cases h2 : p2.1 = p0
            · simp only [h1, h2, ↓reduceDIte]
              have := (g ⟨p1.1, by rw [hsub]; exact Finset.mem_erase.mpr ⟨h1, p1.2⟩⟩).isLt
              exact Fin.mk_lt_mk.mpr (by omega)
            · simp only [h1, h2, ↓reduceDIte]
              exact hg.2.1 ⟨p1.1, by rw [hsub]; exact Finset.mem_erase.mpr ⟨h1, p1.2⟩⟩
                ⟨p2.1, by rw [hsub]; exact Finset.mem_erase.mpr ⟨h2, p2.2⟩⟩ hr hc,
       fun p1 p2 hr hc => by
          by_cases h1 : p1.1 = p0
          · exfalso
            have := hmax_c p2.1 p2.2 (hc.symm.trans (congrArg Prod.snd h1))
            rw [h1] at hr; exact not_lt_of_ge this hr
          · by_cases h2 : p2.1 = p0
            · simp only [h1, h2, ↓reduceDIte]
              have := (g ⟨p1.1, by rw [hsub]; exact Finset.mem_erase.mpr ⟨h1, p1.2⟩⟩).isLt
              exact Fin.mk_lt_mk.mpr (by omega)
            · simp only [h1, h2, ↓reduceDIte]
              exact hg.2.2 ⟨p1.1, by rw [hsub]; exact Finset.mem_erase.mpr ⟨h1, p1.2⟩⟩
                ⟨p2.1, by rw [hsub]; exact Finset.mem_erase.mpr ⟨h2, p2.2⟩⟩ hr hc⟩,
       by simp⟩⟩
  refine Fintype.card_congr { toFun := toFun, invFun := invFun, left_inv := ?_, right_inv := ?_ }
  · rintro ⟨f, hf, hfp0⟩
    apply Subtype.ext; funext p
    dsimp only [toFun, invFun]
    split_ifs with h
    · have hp : p = ⟨p0, hp0⟩ := Subtype.ext h
      rw [hp, hfp0]
    · exact Fin.ext rfl
  · rintro ⟨g, hg⟩
    apply Subtype.ext; funext q
    dsimp only [toFun, invFun]
    simp only [(hmem_sub q).2, ↓reduceDIte]

private lemma f3_step {a b c : ℕ} (hab : b ≤ a) (hbc : c ≤ b) (hpos : 0 < a + b + c) :
    f3 a b c = (if b < a then f3 (a - 1) b c else 0) +
               (if c < b then f3 a (b - 1) c else 0) +
               (if 0 < c then f3 a b (c - 1) else 0) := by
  classical
  let T := {f : Cell3 a b c → Fin (a + b + c) // IsSYTShape a b c f}
  -- Map each SYT `f` to the row index (0, 1, or 2) containing the maximum value `a + b + c - 1`:
  let maxCell (f : T) : Cell3 a b c := Classical.choose (f.2.1.2 ⟨a + b + c - 1, by omega⟩)
  have hmaxCell_spec (f : T) : f.1 (maxCell f) = ⟨a + b + c - 1, by omega⟩ :=
    Classical.choose_spec (f.2.1.2 ⟨a + b + c - 1, by omega⟩)
  -- Partition `Finset.univ : Finset T` by `(maxCell f).1.1 : Fin 3`:
  have hpart : Fintype.card T =
      (Finset.univ.filter fun f : T => (maxCell f).1.1 = 0).card +
      (Finset.univ.filter fun f : T => (maxCell f).1.1 = 1).card +
      (Finset.univ.filter fun f : T => (maxCell f).1.1 = 2).card := by
    have hu : (Finset.univ : Finset T) =
        (Finset.univ.filter fun f : T => (maxCell f).1.1 = 0) ∪
        (Finset.univ.filter fun f : T => (maxCell f).1.1 = 1) ∪
        (Finset.univ.filter fun f : T => (maxCell f).1.1 = 2) := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      generalize (maxCell f).1.1 = r
      fin_cases r <;> simp
    have hd01 : Disjoint (Finset.univ.filter fun f : T => (maxCell f).1.1 = 0)
        (Finset.univ.filter fun f : T => (maxCell f).1.1 = 1) := by
      rw [Finset.disjoint_left]; intro f h0 h1
      rw [Finset.mem_filter] at h0 h1; rw [h0.2] at h1; simp at h1
    have hd012 : Disjoint ((Finset.univ.filter fun f : T => (maxCell f).1.1 = 0) ∪
        (Finset.univ.filter fun f : T => (maxCell f).1.1 = 1))
        (Finset.univ.filter fun f : T => (maxCell f).1.1 = 2) := by
      rw [Finset.disjoint_left]; intro f h01 h2
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at h01
      rw [Finset.mem_filter] at h2
      rcases h01 with h0 | h1 <;> (rw [h2.2] at *; simp at *)
    calc Fintype.card T = (Finset.univ : Finset T).card := rfl
      _ = ((Finset.univ.filter fun f : T => (maxCell f).1.1 = 0) ∪
          (Finset.univ.filter fun f : T => (maxCell f).1.1 = 1) ∪
          (Finset.univ.filter fun f : T => (maxCell f).1.1 = 2)).card := congrArg Finset.card hu
      _ = _ := by rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01]
  have h0 : (Finset.univ.filter fun f : T => (maxCell f).1.1 = 0).card = if b < a then f3 (a - 1) b c else 0 := by
    split_ifs with hba
    · have hp0 : ((0 : Fin 3), a - 1) ∈ Cell3 a b c := mem_Cell3.mpr (by dsimp [InShape]; omega)
      have hsub : Cell3 (a - 1) b c = (Cell3 a b c).erase ((0 : Fin 3), a - 1) := by
        ext ⟨r, j⟩; rw [Finset.mem_erase, mem_Cell3, mem_Cell3]; unfold InShape
        fin_cases r <;> simp <;> omega
      rw [← card_syt_corner ((0 : Fin 3), a - 1) hp0 (by omega) hsub
        (fun q hq hr => by rw [mem_Cell3] at hq; unfold InShape at hq; rw [hr] at hq; dsimp at hq; omega)
        (fun q hq hc => by
          rw [mem_Cell3] at hq; unfold InShape at hq
          rcases q with ⟨r, j⟩; dsimp at hc; subst hc
          fin_cases r <;> dsimp at hq ⊢ <;> omega)]
      rw [← Fintype.card_coe]
      refine Fintype.card_congr {
        toFun := fun ⟨f, hf⟩ => ⟨f.1, f.2, by
          have hr : (maxCell f).1.1 = 0 := (Finset.mem_filter.mp hf).2
          have hmem := (maxCell f).2; rw [mem_Cell3] at hmem; unfold InShape at hmem; rw [hr] at hmem; dsimp at hmem
          have hcol : (maxCell f).1.2 = a - 1 := by
            by_contra hne
            have hlt : (maxCell f).1.2 + 1 < a := by omega
            let q : Cell3 a b c := ⟨((0 : Fin 3), (maxCell f).1.2 + 1), mem_Cell3.mpr (by dsimp [InShape]; exact hlt)⟩
            have hltf := f.2.2.1 (maxCell f) q hr (by dsimp [q]; omega)
            rw [hmaxCell_spec f] at hltf
            have := (f.1 q).isLt; exact absurd hltf (not_lt.mpr (by show (f.1 q).val ≤ a + b + c - 1; omega))
          have hpeq : maxCell f = ⟨((0 : Fin 3), a - 1), hp0⟩ := Subtype.ext (Prod.ext hr hcol)
          rw [← hpeq]; exact hmaxCell_spec f⟩
        invFun := fun ⟨f, hf, hfp⟩ => ⟨⟨f, hf⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hpeq : maxCell ⟨f, hf⟩ = ⟨((0 : Fin 3), a - 1), hp0⟩ :=
            hf.1.1 ((hmaxCell_spec ⟨f, hf⟩).trans hfp.symm)
          rw [hpeq]⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _ hr
      have hmem := (maxCell f).2; rw [mem_Cell3] at hmem; unfold InShape at hmem; rw [hr] at hmem; dsimp at hmem
      have hbelow : ((1 : Fin 3), (maxCell f).1.2) ∈ Cell3 a b c :=
        mem_Cell3.mpr (by dsimp [InShape]; omega)
      have hltf := f.2.2.2 (maxCell f) ⟨((1 : Fin 3), (maxCell f).1.2), hbelow⟩ (by dsimp; rw [hr]; decide) rfl
      rw [hmaxCell_spec f] at hltf
      have := (f.1 ⟨((1 : Fin 3), (maxCell f).1.2), hbelow⟩).isLt
      exact absurd hltf (not_lt.mpr (by show _ ≤ a + b + c - 1; omega))
  have h1 : (Finset.univ.filter fun f : T => (maxCell f).1.1 = 1).card = if c < b then f3 a (b - 1) c else 0 := by
    split_ifs with hcb
    · have hp0 : ((1 : Fin 3), b - 1) ∈ Cell3 a b c := mem_Cell3.mpr (by dsimp [InShape]; omega)
      have hsub : Cell3 a (b - 1) c = (Cell3 a b c).erase ((1 : Fin 3), b - 1) := by
        ext ⟨r, j⟩; rw [Finset.mem_erase, mem_Cell3, mem_Cell3]; unfold InShape
        fin_cases r <;> simp <;> omega
      rw [← card_syt_corner ((1 : Fin 3), b - 1) hp0 (by omega) hsub
        (fun q hq hr => by rw [mem_Cell3] at hq; unfold InShape at hq; rw [hr] at hq; dsimp at hq; omega)
        (fun q hq hc => by
          rw [mem_Cell3] at hq; unfold InShape at hq
          rcases q with ⟨r, j⟩; dsimp at hc; subst hc
          fin_cases r <;> dsimp at hq ⊢ <;> omega)]
      rw [← Fintype.card_coe]
      refine Fintype.card_congr {
        toFun := fun ⟨f, hf⟩ => ⟨f.1, f.2, by
          have hr : (maxCell f).1.1 = 1 := (Finset.mem_filter.mp hf).2
          have hmem := (maxCell f).2; rw [mem_Cell3] at hmem; unfold InShape at hmem; rw [hr] at hmem; dsimp at hmem
          have hcol : (maxCell f).1.2 = b - 1 := by
            by_contra hne
            have hlt : (maxCell f).1.2 + 1 < b := by omega
            let q : Cell3 a b c := ⟨((1 : Fin 3), (maxCell f).1.2 + 1), mem_Cell3.mpr (by dsimp [InShape]; exact hlt)⟩
            have hltf := f.2.2.1 (maxCell f) q hr (by dsimp [q]; omega)
            rw [hmaxCell_spec f] at hltf
            have := (f.1 q).isLt; exact absurd hltf (not_lt.mpr (by show (f.1 q).val ≤ a + b + c - 1; omega))
          have hpeq : maxCell f = ⟨((1 : Fin 3), b - 1), hp0⟩ := Subtype.ext (Prod.ext hr hcol)
          rw [← hpeq]; exact hmaxCell_spec f⟩
        invFun := fun ⟨f, hf, hfp⟩ => ⟨⟨f, hf⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hpeq : maxCell ⟨f, hf⟩ = ⟨((1 : Fin 3), b - 1), hp0⟩ :=
            hf.1.1 ((hmaxCell_spec ⟨f, hf⟩).trans hfp.symm)
          rw [hpeq]⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _ hr
      have hmem := (maxCell f).2; rw [mem_Cell3] at hmem; unfold InShape at hmem; rw [hr] at hmem; dsimp at hmem
      have hbelow : ((2 : Fin 3), (maxCell f).1.2) ∈ Cell3 a b c :=
        mem_Cell3.mpr (by dsimp [InShape]; omega)
      have hltf := f.2.2.2 (maxCell f) ⟨((2 : Fin 3), (maxCell f).1.2), hbelow⟩ (by dsimp; rw [hr]; decide) rfl
      rw [hmaxCell_spec f] at hltf
      have := (f.1 ⟨((2 : Fin 3), (maxCell f).1.2), hbelow⟩).isLt
      exact absurd hltf (not_lt.mpr (by show _ ≤ a + b + c - 1; omega))
  have h2 : (Finset.univ.filter fun f : T => (maxCell f).1.1 = 2).card = if 0 < c then f3 a b (c - 1) else 0 := by
    split_ifs with hc0
    · have hp0 : ((2 : Fin 3), c - 1) ∈ Cell3 a b c := mem_Cell3.mpr (by dsimp [InShape]; omega)
      have hsub : Cell3 a b (c - 1) = (Cell3 a b c).erase ((2 : Fin 3), c - 1) := by
        ext ⟨r, j⟩; rw [Finset.mem_erase, mem_Cell3, mem_Cell3]; unfold InShape
        fin_cases r <;> simp <;> omega
      rw [← card_syt_corner ((2 : Fin 3), c - 1) hp0 (by omega) hsub
        (fun q hq hr => by rw [mem_Cell3] at hq; unfold InShape at hq; rw [hr] at hq; dsimp at hq; omega)
        (fun q _ _ => by rcases q with ⟨r, _⟩; dsimp; fin_cases r <;> decide)]
      rw [← Fintype.card_coe]
      refine Fintype.card_congr {
        toFun := fun ⟨f, hf⟩ => ⟨f.1, f.2, by
          have hr : (maxCell f).1.1 = 2 := (Finset.mem_filter.mp hf).2
          have hmem := (maxCell f).2; rw [mem_Cell3] at hmem; unfold InShape at hmem; rw [hr] at hmem; dsimp at hmem
          have hcol : (maxCell f).1.2 = c - 1 := by
            by_contra hne
            have hlt : (maxCell f).1.2 + 1 < c := by omega
            let q : Cell3 a b c := ⟨((2 : Fin 3), (maxCell f).1.2 + 1), mem_Cell3.mpr (by dsimp [InShape]; exact hlt)⟩
            have hltf := f.2.2.1 (maxCell f) q hr (by dsimp [q]; omega)
            rw [hmaxCell_spec f] at hltf
            have := (f.1 q).isLt; exact absurd hltf (not_lt.mpr (by show (f.1 q).val ≤ a + b + c - 1; omega))
          have hpeq : maxCell f = ⟨((2 : Fin 3), c - 1), hp0⟩ := Subtype.ext (Prod.ext hr hcol)
          rw [← hpeq]; exact hmaxCell_spec f⟩
        invFun := fun ⟨f, hf, hfp⟩ => ⟨⟨f, hf⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hpeq : maxCell ⟨f, hf⟩ = ⟨((2 : Fin 3), c - 1), hp0⟩ :=
            hf.1.1 ((hmaxCell_spec ⟨f, hf⟩).trans hfp.symm)
          rw [hpeq]⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _ hr
      have hmem := (maxCell f).2; rw [mem_Cell3] at hmem; unfold InShape at hmem; rw [hr] at hmem; dsimp at hmem
      omega
  change Fintype.card T = _
  rw [hpart, h0, h1, h2]

private lemma f3_formula (a b c : ℕ) (hab : b ≤ a) (hbc : c ≤ b) :
    (f3 a b c : ℤ) * ((a + 2).factorial : ℤ) * ((b + 1).factorial : ℤ) * (c.factorial : ℤ) =
      ((a + b + c).factorial : ℤ) * ((a : ℤ) - (b : ℤ) + 1) * ((a : ℤ) - (c : ℤ) + 2) * ((b : ℤ) - (c : ℤ) + 1) := by
  suffices h : ∀ N a b c : ℕ, a + b + c = N → b ≤ a → c ≤ b →
      (f3 a b c : ℤ) * ((a + 2).factorial : ℤ) * ((b + 1).factorial : ℤ) * (c.factorial : ℤ) =
        ((a + b + c).factorial : ℤ) * ((a : ℤ) - (b : ℤ) + 1) * ((a : ℤ) - (c : ℤ) + 2) * ((b : ℤ) - (c : ℤ) + 1) from
    h (a + b + c) a b c rfl hab hbc
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro a b c hN hab hbc
    by_cases h0 : N = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      have hc : c = 0 := by omega
      subst ha; subst hb; subst hc
      rw [f3_zero]; norm_num
    · have hst := f3_step hab hbc (by omega)
      have hstz : (f3 a b c : ℤ) =
          (if b < a then (f3 (a - 1) b c : ℤ) else 0) +
          (if c < b then (f3 a (b - 1) c : ℤ) else 0) +
          (if 0 < c then (f3 a b (c - 1) : ℤ) else 0) := by
        rw [hst]; push_cast; split_ifs <;> ring
      rw [hstz, add_mul, add_mul, add_mul, add_mul, add_mul, add_mul]
      have hN1 : ((a + b + c).factorial : ℤ) = ((a + b + c : ℤ)) * ((a + b + c - 1).factorial : ℤ) := by
        have : a + b + c = (a + b + c - 1) + 1 := by omega
        conv_lhs => rw [this]
        rw [Nat.factorial_succ]; push_cast; rw [Nat.cast_sub (by omega : 1 ≤ a + b + c)]; push_cast; ring
      have ht0 : (if b < a then (f3 (a - 1) b c : ℤ) else 0) * ((a + 2).factorial : ℤ) * ((b + 1).factorial : ℤ) * (c.factorial : ℤ) =
          ((a + b + c - 1).factorial : ℤ) * ((a : ℤ) + 2) * ((a : ℤ) - (b : ℤ)) * ((a : ℤ) - (c : ℤ) + 1) * ((b : ℤ) - (c : ℤ) + 1) := by
        split_ifs with hba
        · have ha2 : ((a + 2).factorial : ℤ) = ((a : ℤ) + 2) * ((a - 1 + 2).factorial : ℤ) := by
            have : a + 2 = (a - 1 + 2) + 1 := by omega
            conv_lhs => rw [this]
            rw [Nat.factorial_succ]; push_cast; rw [Nat.cast_sub (by omega : 1 ≤ a)]; push_cast; ring
          have hih := ih (a - 1 + b + c) (by omega) (a - 1) b c rfl (by omega) hbc
          have hsum1 : a - 1 + b + c = a + b + c - 1 := by omega
          rw [hsum1] at hih
          have hsub : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ a)]; simp
          rw [hsub] at hih
          calc _ = ((a : ℤ) + 2) * ((f3 (a - 1) b c : ℤ) * ((a - 1 + 2).factorial : ℤ) * ((b + 1).factorial : ℤ) * (c.factorial : ℤ)) := by rw [ha2]; ring
            _ = _ := by rw [hih]; ring
        · have : (a : ℤ) = (b : ℤ) := by omega
          rw [this]; ring
      have ht1 : (if c < b then (f3 a (b - 1) c : ℤ) else 0) * ((a + 2).factorial : ℤ) * ((b + 1).factorial : ℤ) * (c.factorial : ℤ) =
          ((a + b + c - 1).factorial : ℤ) * ((b : ℤ) + 1) * ((a : ℤ) - (b : ℤ) + 2) * ((a : ℤ) - (c : ℤ) + 2) * ((b : ℤ) - (c : ℤ)) := by
        split_ifs with hcb
        · have hb1 : ((b + 1).factorial : ℤ) = ((b : ℤ) + 1) * ((b - 1 + 1).factorial : ℤ) := by
            have : b + 1 = (b - 1 + 1) + 1 := by omega
            conv_lhs => rw [this]
            rw [Nat.factorial_succ]; push_cast; rw [Nat.cast_sub (by omega : 1 ≤ b)]; push_cast; ring
          have hih := ih (a + (b - 1) + c) (by omega) a (b - 1) c rfl (by omega) (by omega)
          have hsum1 : a + (b - 1) + c = a + b + c - 1 := by omega
          rw [hsum1] at hih
          have hsub : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ b)]; simp
          rw [hsub] at hih
          calc _ = ((b : ℤ) + 1) * ((f3 a (b - 1) c : ℤ) * ((a + 2).factorial : ℤ) * ((b - 1 + 1).factorial : ℤ) * (c.factorial : ℤ)) := by rw [hb1]; ring
            _ = _ := by rw [hih]; ring
        · have : (b : ℤ) = (c : ℤ) := by omega
          rw [this]; ring
      have ht2 : (if 0 < c then (f3 a b (c - 1) : ℤ) else 0) * ((a + 2).factorial : ℤ) * ((b + 1).factorial : ℤ) * (c.factorial : ℤ) =
          ((a + b + c - 1).factorial : ℤ) * (c : ℤ) * ((a : ℤ) - (b : ℤ) + 1) * ((a : ℤ) - (c : ℤ) + 3) * ((b : ℤ) - (c : ℤ) + 2) := by
        split_ifs with hc0
        · have hc1 : (c.factorial : ℤ) = (c : ℤ) * ((c - 1).factorial : ℤ) := by
            have : c = (c - 1) + 1 := by omega
            conv_lhs => rw [this]
            rw [Nat.factorial_succ]; push_cast; rw [Nat.cast_sub (by omega : 1 ≤ c)]; push_cast; ring
          have hih := ih (a + b + (c - 1)) (by omega) a b (c - 1) rfl hab (by omega)
          have hsum1 : a + b + (c - 1) = a + b + c - 1 := by omega
          rw [hsum1] at hih
          have hsub : ((c - 1 : ℕ) : ℤ) = (c : ℤ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ c)]; simp
          rw [hsub] at hih
          calc _ = (c : ℤ) * ((f3 a b (c - 1) : ℤ) * ((a + 2).factorial : ℤ) * ((b + 1).factorial : ℤ) * ((c - 1).factorial : ℤ)) := by rw [hc1]; ring
            _ = _ := by rw [hih]; ring
        · have : (c : ℤ) = 0 := by omega
          rw [this]; ring
      rw [ht0, ht1, ht2, hN1]
      ring

/-!
## Part 2: Bijection expressing `a n` as `∑ m ∈ Icc 1 (n / 2), f3 n (n - 1) (n - 2 * m)`
-/

private lemma rot_mem_cell (n m : ℕ) (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hm2 : 2 * m ≤ n)
    (p : Fin 3 × Fin n) (h0 : ¬ (p.1.val = 0 ∧ p.2.val < 2 * m)) (h1 : ¬ (p.1.val = 1 ∧ p.2.val = 0)) :
    (⟨2 - p.1.val, by omega⟩, n - 1 - p.2.val) ∈ Cell3 n (n - 1) (n - 2 * m) := by
  rw [mem_Cell3]; unfold InShape; rcases p with ⟨r, c⟩; have hclt := c.isLt
  fin_cases r <;> dsimp at h0 h1 ⊢ <;> omega

private def rotBwdFun (n m : ℕ) (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hm2 : 2 * m ≤ n)
    (g : Cell3 n (n - 1) (n - 2 * m) → Fin (n + (n - 1) + (n - 2 * m)))
    (p : Fin 3 × Fin n) : Fin (3 * n) :=
  if h0 : p.1.val = 0 ∧ p.2.val < 2 * m then ⟨p.2.val, by omega⟩
  else if h1 : p.1.val = 1 ∧ p.2.val = 0 then ⟨2 * m, by omega⟩
  else ⟨3 * n - 1 - (g ⟨(⟨2 - p.1.val, by omega⟩, n - 1 - p.2.val),
    rot_mem_cell n m hn hm1 hm2 p h0 h1⟩).val, by omega⟩

set_option maxHeartbeats 1600000 in
private lemma a_eq_sum_f3 (n : ℕ) (hn : 1 ≤ n) :
    a n = ∑ m ∈ Finset.Icc 1 (n / 2), f3 n (n - 1) (n - 2 * m) := by
  classical
  have hn0 : 0 < n := by omega
  let T := {f : Fin 3 × Fin n → Fin (3 * n) // IsSYT3 n f ∧ Entry21Odd n f}
  -- For any `f : T`, `(f (1, 0)).val` is even, positive (`≥ 2`), and `≤ n`,
  -- with `f (0, c) = c` for `c < (f (1, 0)).val` and `f (r, c) > (f (1, 0)).val` elsewhere!
  have hstruct : ∀ f : T,
      let v := (f.1 ((1 : Fin 3), ⟨0, hn0⟩)).val
      Even v ∧ 2 ≤ v ∧ v ≤ n ∧
      (∀ c : Fin n, c.val < v → (f.1 ((0 : Fin 3), c)).val = c.val) ∧
      (∀ p : Fin 3 × Fin n, p ≠ ((1 : Fin 3), ⟨0, hn0⟩) → ¬ (p.1 = 0 ∧ p.2.val < v) → v < (f.1 p).val) := by
    intro f
    dsimp only
    set v := (f.1 ((1 : Fin 3), ⟨0, hn0⟩)).val
    have hodd : Odd (v + 1) := f.2.2 hn0
    have heven : Even v := by
      rcases hodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
    have hpos : 0 < v := by
      have hlt := f.2.1.2.2 0 1 ⟨0, hn0⟩ (by decide)
      exact lt_of_le_of_lt (Nat.zero_le _) hlt
    have hge2 : 2 ≤ v := by rcases heven with ⟨m, hm⟩; omega
    -- Every `p` with `(f.1 p).val < v` must have `p.1 = 0`!
    have hlt_row0 : ∀ p : Fin 3 × Fin n, (f.1 p).val < v → p.1 = 0 := by
      intro ⟨r, c⟩ hlt
      fin_cases r
      · rfl
      · exfalso
        by_cases hc0 : c.val = 0
        · have hc : c = ⟨0, hn0⟩ := Fin.ext hc0
          rw [hc] at hlt; exact lt_irrefl _ hlt
        · have h1 := f.2.1.2.1 1 ⟨0, hn0⟩ c (by show 0 < c.val; omega)
          exact absurd hlt (not_lt.mpr (le_of_lt h1))
      · exfalso
        have h1 := f.2.1.2.2 1 2 c (by decide)
        have h2 : f.1 (1, ⟨0, hn0⟩) ≤ f.1 (1, c) := by
          by_cases hc0 : c.val = 0
          · rw [show c = ⟨0, hn0⟩ from Fin.ext hc0]
          · exact le_of_lt (f.2.1.2.1 1 ⟨0, hn0⟩ c (by show 0 < c.val; omega))
        have h3 : v < (f.1 (2, c)).val := lt_of_le_of_lt h2 h1
        change (f.1 (2, c)).val < v at hlt
        omega
    -- Bijection between `Finset.range v` and `{c : Fin n | (f.1 (0, c)).val < v}`:
    let C0 := (Finset.univ : Finset (Fin n)).filter fun c => (f.1 ((0 : Fin 3), c)).val < v
    have hC0_card : C0.card = v := by
      have hbij : C0.card = (Finset.range v).card := by
        refine Finset.card_bij (fun c _ => (f.1 ((0 : Fin 3), c)).val) ?_ ?_ ?_
        · intro c hc; rw [Finset.mem_filter] at hc; exact Finset.mem_range.mpr hc.2
        · intro c1 _ c2 _ heq
          have := f.2.1.1.1 (Fin.ext heq : f.1 ((0 : Fin 3), c1) = f.1 ((0 : Fin 3), c2))
          exact (Prod.mk.inj this).2
        · intro x hx
          rw [Finset.mem_range] at hx
          have hvlt : v < 3 * n := (f.1 ((1 : Fin 3), ⟨0, hn0⟩)).isLt
          obtain ⟨p, hp⟩ := f.2.1.1.2 ⟨x, by omega⟩
          have hr0 : p.1 = 0 := hlt_row0 p (by rw [hp]; exact hx)
          refine ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · have hpeq : ((0 : Fin 3), p.2) = p := Prod.ext hr0.symm rfl
            rw [hpeq, hp]; exact hx
          · have hpeq : ((0 : Fin 3), p.2) = p := Prod.ext hr0.symm rfl
            rw [hpeq, hp]
      rw [hbij, Finset.card_range]
    have hv_le : v ≤ n := by
      have := Finset.card_le_univ C0
      rw [hC0_card, Fintype.card_fin] at this; exact this
    -- Since row 0 is strictly increasing, `C0 = {c : Fin n | c.val < v}` and `f (0, c) = c` for `c < v`!
    have hrow0_mono : ∀ c1 c2 : Fin n, c1.val < c2.val → (f.1 ((0 : Fin 3), c1)).val < (f.1 ((0 : Fin 3), c2)).val :=
      fun c1 c2 h => f.2.1.2.1 0 c1 c2 h
    have hrow0_ge : ∀ c : Fin n, c.val ≤ (f.1 ((0 : Fin 3), c)).val := by
      intro c
      suffices h : ∀ k (hk : k < n), k ≤ (f.1 ((0 : Fin 3), ⟨k, hk⟩)).val from h c.val c.isLt
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hlt := hrow0_mono ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by dsimp; omega)
        omega
    have hC0_eq : C0 = (Finset.univ : Finset (Fin n)).filter fun c => c.val < v := by
      apply Finset.eq_of_subset_of_card_le
      · intro c hc
        rw [Finset.mem_filter] at hc ⊢
        exact ⟨Finset.mem_univ _, lt_of_le_of_lt (hrow0_ge c) hc.2⟩
      · rw [hC0_card]
        have hcard_lt : ((Finset.univ : Finset (Fin n)).filter fun c => c.val < v).card = v := by
          have hb : ((Finset.univ : Finset (Fin n)).filter fun c => c.val < v).card = (Finset.range v).card := by
            refine Finset.card_bij (fun c _ => c.val) ?_ ?_ ?_
            · intro c hc; rw [Finset.mem_filter] at hc; exact Finset.mem_range.mpr hc.2
            · intro c1 _ c2 _ h; exact Fin.ext h
            · intro x hx; rw [Finset.mem_range] at hx
              exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
          rw [hb, Finset.card_range]
        omega
    have hrow0_id : ∀ c : Fin n, c.val < v → (f.1 ((0 : Fin 3), c)).val = c.val := by
      -- Induct downward from `v - 1` or note `c.val ≤ f(0, c) < v` and strictly increasing forces equality!
      intro c hcv
      suffices h : ∀ d (hd : d < v), (f.1 ((0 : Fin 3), ⟨v - 1 - d, by omega⟩)).val ≤ v - 1 - d by
        have hle := h (v - 1 - c.val) (by omega)
        have hce : (⟨v - 1 - (v - 1 - c.val), by omega⟩ : Fin n) = c := Fin.ext (by dsimp; omega)
        rw [hce] at hle
        have hge := hrow0_ge c
        omega
      intro d
      induction d with
      | zero =>
        intro hd
        have hmem : (⟨v - 1 - 0, by omega⟩ : Fin n) ∈ C0 := by
          rw [hC0_eq, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp; omega⟩
        rw [Finset.mem_filter] at hmem; omega
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hlt := hrow0_mono ⟨v - 1 - (d + 1), by omega⟩ ⟨v - 1 - d, by omega⟩ (by dsimp; omega)
        omega
    refine ⟨heven, hge2, hv_le, hrow0_id, ?_⟩
    intro p hne hnot
    by_contra hle
    have hlt_or_eq : (f.1 p).val < v ∨ (f.1 p).val = v := by omega
    rcases hlt_or_eq with hlt | heqv
    · have hr0 : p.1 = 0 := hlt_row0 p hlt
      have hmem : p.2 ∈ C0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hpeq : ((0 : Fin 3), p.2) = p := Prod.ext hr0.symm rfl
        rw [hpeq]; exact hlt⟩
      rw [hC0_eq, Finset.mem_filter] at hmem
      exact hnot ⟨hr0, hmem.2⟩
    · exact hne (f.2.1.1.1 (Fin.ext heqv : f.1 p = f.1 ((1 : Fin 3), ⟨0, hn0⟩)))
  -- Partition `T` by `m = (f.1 (1, 0)).val / 2 ∈ Finset.Icc 1 (n / 2)`:
  unfold a
  change (Finset.univ : Finset T).card = _
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := fun f : T => (f.1 ((1 : Fin 3), ⟨0, hn0⟩)).val / 2)
      (t := Finset.Icc 1 (n / 2)) (fun f _ => by
        have ⟨_, hge2, hvle, _, _⟩ := hstruct f
        rw [Finset.mem_Icc]; omega)]
  simp_rw [← Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_Icc] at hm
  have hm2 : 2 * m ≤ n := by omega
  -- Explicit 180-degree rotation bijection between the fiber at `m` and `f3 n (n - 1) (n - 2 * m)`!
  unfold f3
  rw [← Fintype.card_coe]
  let rotFwd : {f : T // f ∈ Finset.univ.filter fun f : T => (f.1 ((1 : Fin 3), ⟨0, hn0⟩)).val / 2 = m} →
      {g : Cell3 n (n - 1) (n - 2 * m) → Fin (n + (n - 1) + (n - 2 * m)) // IsSYTShape n (n - 1) (n - 2 * m) g} :=
    fun ⟨f, hf⟩ =>
    have hst := hstruct f
    have hv_eq : (f.1 ((1 : Fin 3), ⟨0, hn0⟩)).val = 2 * m := by
      have hd : (f.1 ((1 : Fin 3), ⟨0, hn0⟩)).val / 2 = m := (Finset.mem_filter.mp hf).2
      rcases hst.1 with ⟨k, hk⟩; omega
    let hmap_cell : Cell3 n (n - 1) (n - 2 * m) → Fin 3 × Fin n := fun q =>
      (⟨2 - q.1.1.val, by omega⟩, ⟨n - 1 - q.1.2, by
        have hq := mem_Cell3.mp q.2; unfold InShape at hq
        rcases q with ⟨⟨r, j⟩, _⟩; fin_cases r <;> dsimp at hq ⊢ <;> omega⟩)
    have hmap_gt : ∀ q : Cell3 n (n - 1) (n - 2 * m), 2 * m < (f.1 (hmap_cell q)).val := fun q => by
      rw [← hv_eq]
      apply hst.2.2.2.2 (hmap_cell q)
      · intro heq
        have hr := congrArg (fun x => x.1.val) heq
        have hc := congrArg (fun x => x.2.val) heq
        dsimp [hmap_cell] at hr hc
        have hq := mem_Cell3.mp q.2; unfold InShape at hq
        rcases q with ⟨⟨r, j⟩, _⟩; fin_cases r <;> dsimp at hr hc hq <;> omega
      · rintro ⟨hr, hc⟩
        have hrv := congrArg Fin.val hr
        dsimp [hmap_cell] at hrv hc
        have hq := mem_Cell3.mp q.2; unfold InShape at hq
        rcases q with ⟨⟨r, j⟩, _⟩; fin_cases r <;> dsimp at hrv hc hq <;> omega
    ⟨fun q => ⟨3 * n - 1 - (f.1 (hmap_cell q)).val, by
        have := hmap_gt q; have := (f.1 (hmap_cell q)).isLt; omega⟩,
      ⟨⟨fun q1 q2 heq => by
          have hv := congrArg Fin.val heq; dsimp only at hv
          have h1 := (f.1 (hmap_cell q1)).isLt; have h2 := (f.1 (hmap_cell q2)).isLt
          have hfeq : f.1 (hmap_cell q1) = f.1 (hmap_cell q2) := Fin.ext (by omega)
          have hceq := f.2.1.1.1 hfeq
          have hr := congrArg (fun x => x.1.val) hceq
          have hc := congrArg (fun x => x.2.val) hceq
          dsimp [hmap_cell] at hr hc
          have hq1 := mem_Cell3.mp q1.2; have hq2 := mem_Cell3.mp q2.2
          unfold InShape at hq1 hq2
          apply Subtype.ext; apply Prod.ext
          · apply Fin.ext; omega
          · rcases q1 with ⟨⟨r1, j1⟩, _⟩; rcases q2 with ⟨⟨r2, j2⟩, _⟩
            fin_cases r1 <;> fin_cases r2 <;> dsimp at hr hc hq1 hq2 ⊢ <;> omega,
        fun y => by
          obtain ⟨p, hp⟩ := f.2.1.1.2 ⟨3 * n - 1 - y.val, by omega⟩
          have hp_gt : 2 * m < (f.1 p).val := by rw [hp]; dsimp; omega
          have hp_ne10 : p ≠ ((1 : Fin 3), ⟨0, hn0⟩) := fun h => by rw [h] at hp_gt; omega
          have hp_not0 : ¬ (p.1 = 0 ∧ p.2.val < 2 * m) := by
            rintro ⟨hr0, hc0⟩
            have hid := hst.2.2.2.1 p.2 (by rw [hv_eq]; exact hc0)
            have hpeq : ((0 : Fin 3), p.2) = p := Prod.ext hr0.symm rfl
            rw [hpeq] at hid; omega
          have hqmem : (⟨2 - p.1.val, by omega⟩, n - 1 - p.2.val) ∈ Cell3 n (n - 1) (n - 2 * m) := by
            rw [mem_Cell3]; unfold InShape
            rcases p with ⟨r, c⟩
            have hclt := c.isLt
            fin_cases r <;> dsimp at hp_ne10 hp_not0 ⊢
            · omega
            · have hcne0 : c.val ≠ 0 := fun h => hp_ne10 (Prod.ext rfl (Fin.ext h))
              omega
            · omega
          refine ⟨⟨(⟨2 - p.1.val, by omega⟩, n - 1 - p.2.val), hqmem⟩, Fin.ext ?_⟩
          dsimp only
          have hback : hmap_cell ⟨(⟨2 - p.1.val, by omega⟩, n - 1 - p.2.val), hqmem⟩ = p := by
            apply Prod.ext
            · apply Fin.ext; dsimp [hmap_cell]; have := p.1.isLt; omega
            · apply Fin.ext; dsimp [hmap_cell]; have := p.2.isLt; omega
          rw [hback, hp]; dsimp; omega⟩,
       fun q1 q2 hr hc => by
          apply Fin.mk_lt_mk.mpr
          have h1 := (f.1 (hmap_cell q1)).isLt; have h2 := (f.1 (hmap_cell q2)).isLt
          have hlt := f.2.1.2.1 ⟨2 - q1.1.1.val, by omega⟩
            ⟨n - 1 - q2.1.2, by
              have hq := mem_Cell3.mp q2.2; unfold InShape at hq
              rcases q2 with ⟨⟨r2, j2⟩, _⟩; fin_cases r2 <;> dsimp at hq ⊢ <;> omega⟩
            ⟨n - 1 - q1.1.2, by
              have hq := mem_Cell3.mp q1.2; unfold InShape at hq
              rcases q1 with ⟨⟨r1, j1⟩, _⟩; fin_cases r1 <;> dsimp at hq ⊢ <;> omega⟩
            (by
              show n - 1 - q2.1.2 < n - 1 - q1.1.2
              have hq2 := mem_Cell3.mp q2.2; unfold InShape at hq2
              rcases q2 with ⟨⟨r2, j2⟩, _⟩; fin_cases r2 <;> dsimp at hq2 hc ⊢ <;> omega)
          have hr' : (⟨2 - q2.1.1.val, by omega⟩ : Fin 3) = ⟨2 - q1.1.1.val, by omega⟩ := by
            apply Fin.ext; dsimp; rw [hr]
          have hlt' : (f.1 (hmap_cell q2)).val < (f.1 (hmap_cell q1)).val := by
            dsimp only [hmap_cell]; rw [hr']; exact hlt
          omega,
       fun q1 q2 hr hc => by
          apply Fin.mk_lt_mk.mpr
          have h1 := (f.1 (hmap_cell q1)).isLt; have h2 := (f.1 (hmap_cell q2)).isLt
          have hlt := f.2.1.2.2 ⟨2 - q2.1.1.val, by omega⟩ ⟨2 - q1.1.1.val, by omega⟩
            ⟨n - 1 - q1.1.2, by
              have hq := mem_Cell3.mp q1.2; unfold InShape at hq
              rcases q1 with ⟨⟨r1, j1⟩, _⟩; fin_cases r1 <;> dsimp at hq ⊢ <;> omega⟩
            (by show 2 - q2.1.1.val < 2 - q1.1.1.val; have := q2.1.1.isLt; exact Nat.sub_lt_sub_left (by omega) hr)
          have hc' : (⟨n - 1 - q2.1.2, by
              have hq := mem_Cell3.mp q2.2; unfold InShape at hq
              rcases q2 with ⟨⟨r2, j2⟩, _⟩; fin_cases r2 <;> dsimp at hq ⊢ <;> omega⟩ : Fin n) =
            ⟨n - 1 - q1.1.2, by
              have hq := mem_Cell3.mp q1.2; unfold InShape at hq
              rcases q1 with ⟨⟨r1, j1⟩, _⟩; fin_cases r1 <;> dsimp at hq ⊢ <;> omega⟩ := by
            apply Fin.ext; dsimp; rw [hc]
          have hlt' : (f.1 (hmap_cell q2)).val < (f.1 (hmap_cell q1)).val := by
            dsimp only [hmap_cell]; rw [hc']; exact hlt
          omega⟩⟩
  let rotBwd : {g : Cell3 n (n - 1) (n - 2 * m) → Fin (n + (n - 1) + (n - 2 * m)) // IsSYTShape n (n - 1) (n - 2 * m) g} →
      {f : T // f ∈ Finset.univ.filter fun f : T => (f.1 ((1 : Fin 3), ⟨0, hn0⟩)).val / 2 = m} :=
    fun ⟨g, hg⟩ =>
    have hmem_of : ∀ p : Fin 3 × Fin n, ¬ (p.1.val = 0 ∧ p.2.val < 2 * m) → ¬ (p.1.val = 1 ∧ p.2.val = 0) →
        (⟨2 - p.1.val, by omega⟩, n - 1 - p.2.val) ∈ Cell3 n (n - 1) (n - 2 * m) :=
      rot_mem_cell n m hn hm.1 hm2
    let fFun : Fin 3 × Fin n → Fin (3 * n) := rotBwdFun n m hn hm.1 hm2 g
    have hf_syt : IsSYT3 n fFun := by
      have hgt2m : ∀ q : Cell3 n (n - 1) (n - 2 * m), 2 * m < 3 * n - 1 - (g q).val := fun q => by
        have := (g q).isLt; omega
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · intro p1 p2 heq
        dsimp only [fFun, rotBwdFun] at heq
        by_cases ha1 : p1.1.val = 0 ∧ p1.2.val < 2 * m <;> by_cases ha2 : p2.1.val = 0 ∧ p2.2.val < 2 * m
        · rw [dif_pos ha1, dif_pos ha2] at heq
          have hv := congrArg Fin.val heq; dsimp at hv
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext hv)
        · rw [dif_pos ha1, dif_neg ha2] at heq
          by_cases hb2 : p2.1.val = 1 ∧ p2.2.val = 0
          · rw [dif_pos hb2] at heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
          · rw [dif_neg hb2] at heq; have hv := congrArg Fin.val heq; dsimp at hv
            have := hgt2m ⟨(⟨2 - p2.1.val, by omega⟩, n - 1 - p2.2.val), hmem_of p2 ha2 hb2⟩; omega
        · rw [dif_neg ha1, dif_pos ha2] at heq
          by_cases hb1 : p1.1.val = 1 ∧ p1.2.val = 0
          · rw [dif_pos hb1] at heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
          · rw [dif_neg hb1] at heq; have hv := congrArg Fin.val heq; dsimp at hv
            have := hgt2m ⟨(⟨2 - p1.1.val, by omega⟩, n - 1 - p1.2.val), hmem_of p1 ha1 hb1⟩; omega
        · rw [dif_neg ha1, dif_neg ha2] at heq
          by_cases hb1 : p1.1.val = 1 ∧ p1.2.val = 0 <;> by_cases hb2 : p2.1.val = 1 ∧ p2.2.val = 0
          · exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          · rw [dif_pos hb1, dif_neg hb2] at heq; have hv := congrArg Fin.val heq; dsimp at hv
            have := hgt2m ⟨(⟨2 - p2.1.val, by omega⟩, n - 1 - p2.2.val), hmem_of p2 ha2 hb2⟩; omega
          · rw [dif_neg hb1, dif_pos hb2] at heq; have hv := congrArg Fin.val heq; dsimp at hv
            have := hgt2m ⟨(⟨2 - p1.1.val, by omega⟩, n - 1 - p1.2.val), hmem_of p1 ha1 hb1⟩; omega
          · rw [dif_neg hb1, dif_neg hb2] at heq
            have hv := congrArg Fin.val heq; dsimp at hv
            have h1 := (g ⟨(⟨2 - p1.1.val, by omega⟩, n - 1 - p1.2.val), hmem_of p1 ha1 hb1⟩).isLt
            have h2 := (g ⟨(⟨2 - p2.1.val, by omega⟩, n - 1 - p2.2.val), hmem_of p2 ha2 hb2⟩).isLt
            have hge : (⟨(⟨2 - p1.1.val, by omega⟩, n - 1 - p1.2.val), hmem_of p1 ha1 hb1⟩ : Cell3 n (n - 1) (n - 2 * m)) =
                ⟨(⟨2 - p2.1.val, by omega⟩, n - 1 - p2.2.val), hmem_of p2 ha2 hb2⟩ :=
              hg.1.1 (Fin.ext (by omega))
            have hr := congrArg (fun x => x.1.1.val) hge
            have hc := congrArg (fun x => x.1.2) hge
            dsimp only at hr hc
            have hr1 := p1.1.isLt; have hr2 := p2.1.isLt
            have hc1 := p1.2.isLt; have hc2 := p2.2.isLt
            exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro y
        by_cases hy0 : y.val < 2 * m
        · refine ⟨(0, ⟨y.val, by omega⟩), ?_⟩
          dsimp only [fFun, rotBwdFun]; rw [dif_pos ⟨rfl, hy0⟩]
        · by_cases hy1 : y.val = 2 * m
          · refine ⟨(1, ⟨0, hn0⟩), ?_⟩
            dsimp only [fFun, rotBwdFun]; rw [dif_neg (by simp), dif_pos ⟨rfl, rfl⟩]; exact Fin.ext (by dsimp; omega)
          · obtain ⟨q, hq⟩ := hg.1.2 ⟨3 * n - 1 - y.val, by omega⟩
            have hqm := mem_Cell3.mp q.2; unfold InShape at hqm
            let p : Fin 3 × Fin n := (⟨2 - q.1.1.val, by omega⟩, ⟨n - 1 - q.1.2, by
              rcases q with ⟨⟨r, j⟩, _⟩; fin_cases r <;> dsimp at hqm ⊢ <;> omega⟩)
            have ha : ¬ (p.1.val = 0 ∧ p.2.val < 2 * m) := by
              rintro ⟨hr, hc⟩; dsimp [p] at hr hc
              rcases q with ⟨⟨r, j⟩, _⟩; fin_cases r <;> dsimp at hr hc hqm <;> omega
            have hb : ¬ (p.1.val = 1 ∧ p.2.val = 0) := by
              rintro ⟨hr, hc⟩; dsimp [p] at hr hc
              rcases q with ⟨⟨r, j⟩, _⟩; fin_cases r <;> dsimp at hr hc hqm <;> omega
            refine ⟨p, ?_⟩
            dsimp only [fFun, rotBwdFun]; rw [dif_neg ha, dif_neg hb]
            apply Fin.ext; dsimp only
            have hgeq : g ⟨(⟨2 - p.1.val, by omega⟩, n - 1 - p.2.val), hmem_of p ha hb⟩ = g q :=
              congrArg g (Subtype.ext (Prod.ext
                (Fin.ext (by dsimp [p]; have := q.1.1.isLt; omega))
                (by dsimp [p]; rcases q with ⟨⟨r, j⟩, _⟩; fin_cases r <;> dsimp at hqm ⊢ <;> omega)))
            rw [hgeq, hq]; dsimp; omega
      · intro r c1 c2 hlt
        dsimp only [fFun, rotBwdFun]
        by_cases ha1 : r.val = 0 ∧ c1.val < 2 * m <;> by_cases ha2 : r.val = 0 ∧ c2.val < 2 * m
        · rw [dif_pos ha1, dif_pos ha2]; exact Fin.mk_lt_mk.mpr hlt
        · rw [dif_pos ha1, dif_neg ha2]
          have hb2 : ¬ (r.val = 1 ∧ c2.val = 0) := by omega
          rw [dif_neg hb2]
          apply Fin.mk_lt_mk.mpr
          have := hgt2m ⟨(⟨2 - r.val, by omega⟩, n - 1 - c2.val), hmem_of (r, c2) ha2 hb2⟩; omega
        · exfalso; have : c1.val < c2.val := hlt; omega
        · rw [dif_neg ha1, dif_neg ha2]
          by_cases hb1 : r.val = 1 ∧ c1.val = 0
          · have hb2 : ¬ (r.val = 1 ∧ c2.val = 0) := by have : c1.val < c2.val := hlt; omega
            rw [dif_pos hb1, dif_neg hb2]
            apply Fin.mk_lt_mk.mpr
            have := hgt2m ⟨(⟨2 - r.val, by omega⟩, n - 1 - c2.val), hmem_of (r, c2) ha2 hb2⟩; omega
          · have hb2 : ¬ (r.val = 1 ∧ c2.val = 0) := by have : c1.val < c2.val := hlt; omega
            rw [dif_neg hb1, dif_neg hb2]
            apply Fin.mk_lt_mk.mpr
            have hglt := hg.2.1 ⟨(⟨2 - r.val, by omega⟩, n - 1 - c2.val), hmem_of (r, c2) ha2 hb2⟩
              ⟨(⟨2 - r.val, by omega⟩, n - 1 - c1.val), hmem_of (r, c1) ha1 hb1⟩ rfl
              (by show n - 1 - c2.val < n - 1 - c1.val; have := c2.isLt; exact Nat.sub_lt_sub_left (by omega) hlt)
            have hlt1 := (g ⟨(⟨2 - r.val, by omega⟩, n - 1 - c1.val), hmem_of (r, c1) ha1 hb1⟩).isLt
            have hlt2 := (g ⟨(⟨2 - r.val, by omega⟩, n - 1 - c2.val), hmem_of (r, c2) ha2 hb2⟩).isLt
            have hval : (g ⟨(⟨2 - r.val, by omega⟩, n - 1 - c2.val), hmem_of (r, c2) ha2 hb2⟩).val <
                (g ⟨(⟨2 - r.val, by omega⟩, n - 1 - c1.val), hmem_of (r, c1) ha1 hb1⟩).val := hglt
            omega
      · intro r1 r2 c hlt
        dsimp only [fFun, rotBwdFun]
        by_cases ha1 : r1.val = 0 ∧ c.val < 2 * m
        · have ha2 : ¬ (r2.val = 0 ∧ c.val < 2 * m) := by have : r1.val < r2.val := hlt; omega
          rw [dif_pos ha1, dif_neg ha2]
          by_cases hb2 : r2.val = 1 ∧ c.val = 0
          · rw [dif_pos hb2]; exact Fin.mk_lt_mk.mpr ha1.2
          · rw [dif_neg hb2]; apply Fin.mk_lt_mk.mpr
            have := hgt2m ⟨(⟨2 - r2.val, by omega⟩, n - 1 - c.val), hmem_of (r2, c) ha2 hb2⟩; omega
        · have ha2 : ¬ (r2.val = 0 ∧ c.val < 2 * m) := by have : r1.val < r2.val := hlt; omega
          rw [dif_neg ha1, dif_neg ha2]
          by_cases hb1 : r1.val = 1 ∧ c.val = 0
          · have hb2 : ¬ (r2.val = 1 ∧ c.val = 0) := by have : r1.val < r2.val := hlt; omega
            rw [dif_pos hb1, dif_neg hb2]; apply Fin.mk_lt_mk.mpr
            have := hgt2m ⟨(⟨2 - r2.val, by omega⟩, n - 1 - c.val), hmem_of (r2, c) ha2 hb2⟩; omega
          · have hb2 : ¬ (r2.val = 1 ∧ c.val = 0) := by
              rintro ⟨hr2, hc0⟩; have : r1.val < r2.val := hlt
              have hr1 : r1.val = 0 := by omega
              exact ha1 ⟨hr1, by omega⟩
            rw [dif_neg hb1, dif_neg hb2]
            apply Fin.mk_lt_mk.mpr
            have hglt := hg.2.2 ⟨(⟨2 - r2.val, by omega⟩, n - 1 - c.val), hmem_of (r2, c) ha2 hb2⟩
              ⟨(⟨2 - r1.val, by omega⟩, n - 1 - c.val), hmem_of (r1, c) ha1 hb1⟩
              (by show 2 - r2.val < 2 - r1.val; have := r2.isLt; exact Nat.sub_lt_sub_left (by omega) hlt) rfl
            have hlt1 := (g ⟨(⟨2 - r1.val, by omega⟩, n - 1 - c.val), hmem_of (r1, c) ha1 hb1⟩).isLt
            have hlt2 := (g ⟨(⟨2 - r2.val, by omega⟩, n - 1 - c.val), hmem_of (r2, c) ha2 hb2⟩).isLt
            have hval : (g ⟨(⟨2 - r2.val, by omega⟩, n - 1 - c.val), hmem_of (r2, c) ha2 hb2⟩).val <
                (g ⟨(⟨2 - r1.val, by omega⟩, n - 1 - c.val), hmem_of (r1, c) ha1 hb1⟩).val := hglt
            omega
    have hf10 : fFun ((1 : Fin 3), ⟨0, hn0⟩) = ⟨2 * m, by omega⟩ := by
      dsimp only [fFun, rotBwdFun]; rw [dif_neg (by simp), dif_pos ⟨rfl, rfl⟩]
    ⟨⟨fFun, hf_syt, fun _ => by rw [hf10]; exact ⟨m, rfl⟩⟩,
     Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
       change (fFun ((1 : Fin 3), ⟨0, hn0⟩)).val / 2 = m
       rw [hf10]; dsimp; omega⟩⟩
  refine Fintype.card_congr { toFun := rotFwd, invFun := rotBwd, left_inv := ?_, right_inv := ?_ }
  · rintro ⟨f, hf⟩
    apply Subtype.ext; apply Subtype.ext; funext p
    have hst := hstruct f
    have hv_eq : (f.1 ((1 : Fin 3), ⟨0, hn0⟩)).val = 2 * m := by
      have hd : (f.1 ((1 : Fin 3), ⟨0, hn0⟩)).val / 2 = m := (Finset.mem_filter.mp hf).2
      rcases hst.1 with ⟨k, hk⟩; omega
    dsimp only [rotFwd, rotBwd, rotBwdFun]
    by_cases ha : p.1.val = 0 ∧ p.2.val < 2 * m
    · rw [dif_pos ha]
      have hp0 : p = ((0 : Fin 3), p.2) := Prod.ext (Fin.ext ha.1) rfl
      apply Fin.ext; dsimp; rw [hp0]
      exact (hst.2.2.2.1 p.2 (by rw [hv_eq]; exact ha.2)).symm
    · rw [dif_neg ha]
      by_cases hb : p.1.val = 1 ∧ p.2.val = 0
      · rw [dif_pos hb]
        have hp1 : p = ((1 : Fin 3), ⟨0, hn0⟩) := Prod.ext (Fin.ext hb.1) (Fin.ext hb.2)
        apply Fin.ext; dsimp; rw [hp1, hv_eq]
      · rw [dif_neg hb]
        apply Fin.ext; dsimp
        have hfeq : (f.1 (⟨2 - (2 - p.1.val), by omega⟩, ⟨n - 1 - (n - 1 - p.2.val), by omega⟩)).val = (f.1 p).val :=
          congrArg (fun x => (f.1 x).val)
            (Prod.ext (Fin.ext (by dsimp; have := p.1.isLt; omega)) (Fin.ext (by dsimp; have := p.2.isLt; omega)))
        rw [hfeq]
        have hlt := (f.1 p).isLt; omega
  · rintro ⟨g, hg⟩
    apply Subtype.ext; funext q
    rcases q with ⟨⟨r, j⟩, hq⟩
    have hqm := mem_Cell3.mp hq; unfold InShape at hqm
    let p0 : Fin 3 × Fin n := (⟨2 - r.val, by omega⟩, ⟨n - 1 - j, by
        fin_cases r <;> dsimp at hqm ⊢ <;> omega⟩)
    have hval : (rotBwdFun n m hn hm.1 hm2 g p0).val = 3 * n - 1 - (g ⟨(r, j), hq⟩).val := by
      unfold rotBwdFun
      have ha : ¬ (p0.1.val = 0 ∧ p0.2.val < 2 * m) := by
        dsimp [p0]; fin_cases r <;> dsimp at hqm ⊢ <;> omega
      have hb : ¬ (p0.1.val = 1 ∧ p0.2.val = 0) := by
        dsimp [p0]; fin_cases r <;> dsimp at hqm ⊢ <;> omega
      rw [dif_neg ha, dif_neg hb]
      dsimp only
      have hgeq : (g ⟨(⟨2 - p0.1.val, by omega⟩, n - 1 - p0.2.val),
          rot_mem_cell n m hn hm.1 hm2 p0 ha hb⟩).val = (g ⟨(r, j), hq⟩).val :=
        congrArg (fun x => (g x).val) (Subtype.ext (Prod.ext
          (Fin.ext (by dsimp [p0]; have := r.isLt; omega))
          (by dsimp [p0]; fin_cases r <;> dsimp at hqm ⊢ <;> omega)))
      rw [hgeq]
    apply Fin.ext
    change 3 * n - 1 - (rotBwdFun n m hn hm.1 hm2 g p0).val = (g ⟨(r, j), hq⟩).val
    rw [hval]
    have := (g ⟨(r, j), hq⟩).isLt; omega

/-!
## Part 3: Hypergeometric form and Zeilberger telescoping for Mathar's recurrence
-/

private def F (n m : ℕ) : ℚ :=
  if 1 ≤ m ∧ 2 * m ≤ n then
    (8 : ℚ) * (m : ℚ) * ((m : ℚ) + 1) * ((3 * n - 1 - 2 * m).factorial : ℚ) /
      (((n + 2).factorial : ℚ) * (n.factorial : ℚ) * ((n - 2 * m).factorial : ℚ))
  else 0

private lemma a_eq_sum_F (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = ∑ m ∈ Finset.Icc 1 (n / 2), F n m := by
  rw [a_eq_sum_f3 n hn, Nat.cast_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_Icc] at hm
  have h2m : 2 * m ≤ n := by omega
  have hf := f3_formula n (n - 1) (n - 2 * m) (by omega) (by omega)
  have hfq : (f3 n (n - 1) (n - 2 * m) : ℚ) * ((n + 2).factorial : ℚ) * (((n - 1) + 1).factorial : ℚ) * ((n - 2 * m).factorial : ℚ) =
      ((n + (n - 1) + (n - 2 * m)).factorial : ℚ) * ((n : ℚ) - ((n - 1 : ℕ) : ℚ) + 1) *
      ((n : ℚ) - ((n - 2 * m : ℕ) : ℚ) + 2) * (((n - 1 : ℕ) : ℚ) - ((n - 2 * m : ℕ) : ℚ) + 1) := by
    exact_mod_cast hf
  have hsub1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by rw [Nat.cast_sub hn]; simp
  have hsub2 : ((n - 2 * m : ℕ) : ℚ) = (n : ℚ) - 2 * (m : ℚ) := by rw [Nat.cast_sub h2m]; push_cast; ring
  have hsum_eq : n + (n - 1) + (n - 2 * m) = 3 * n - 1 - 2 * m := by omega
  have hnm1 : n - 1 + 1 = n := by omega
  rw [hsub1, hsub2, hsum_eq, hnm1] at hfq
  unfold F
  rw [if_pos ⟨hm.1, h2m⟩]
  have hden : ((n + 2).factorial : ℚ) * (n.factorial : ℚ) * ((n - 2 * m).factorial : ℚ) ≠ 0 := by
    positivity
  rw [eq_div_iff hden]
  linarith

private def P (n k : ℚ) : ℚ :=
  (483840 : ℚ) * k + (2267136 : ℚ) * k ^ 2 + (3546240 : ℚ) * k ^ 3 + (1422720 : ℚ) * k ^ 4
   - (2110080 : ℚ) * k ^ 5 - (3115392 : ℚ) * k ^ 6 - (1827840 : ℚ) * k ^ 7 - (568320 : ℚ) * k ^ 8
   - (92160 : ℚ) * k ^ 9 - (6144 : ℚ) * k ^ 10 - (2191104 : ℚ) * n * k - (8754240 : ℚ) * n * k ^ 2
   - (9805504 : ℚ) * n * k ^ 3 + (1219072 : ℚ) * n * k ^ 4 + (9863360 : ℚ) * n * k ^ 5 + (7417408 : ℚ) * n * k ^ 6
   + (2194688 : ℚ) * n * k ^ 7 + (126976 : ℚ) * n * k ^ 8 - (61440 : ℚ) * n * k ^ 9 - (9216 : ℚ) * n * k ^ 10
   + (2578560 : ℚ) * n ^ 2 * k + (7421312 : ℚ) * n ^ 2 * k ^ 2 + (1443584 : ℚ) * n ^ 2 * k ^ 3 - (9551104 : ℚ) * n ^ 2 * k ^ 4
   - (6640640 : ℚ) * n ^ 2 * k ^ 5 + (1326720 : ℚ) * n ^ 2 * k ^ 6 + (2549376 : ℚ) * n ^ 2 * k ^ 7 + (806144 : ℚ) * n ^ 2 * k ^ 8
   + (69120 : ℚ) * n ^ 2 * k ^ 9 - (3072 : ℚ) * n ^ 2 * k ^ 10 + (1063680 : ℚ) * n ^ 3 * k + (6599248 : ℚ) * n ^ 3 * k ^ 2
   + (11874624 : ℚ) * n ^ 3 * k ^ 3 + (2586032 : ℚ) * n ^ 3 * k ^ 4 - (10496960 : ℚ) * n ^ 3 * k ^ 5 - (9106688 : ℚ) * n ^ 3 * k ^ 6
   - (2479744 : ℚ) * n ^ 3 * k ^ 7 - (78592 : ℚ) * n ^ 3 * k ^ 8 + (38400 : ℚ) * n ^ 3 * k ^ 9 - (3520128 : ℚ) * n ^ 4 * k
   - (11567808 : ℚ) * n ^ 4 * k ^ 2 - (6852640 : ℚ) * n ^ 4 * k ^ 3 + (9147392 : ℚ) * n ^ 4 * k ^ 4 + (10897312 : ℚ) * n ^ 4 * k ^ 5
   + (2609856 : ℚ) * n ^ 4 * k ^ 6 - (524544 : ℚ) * n ^ 4 * k ^ 7 - (189440 : ℚ) * n ^ 4 * k ^ 8 + (1573872 : ℚ) * n ^ 5 * k
   + (3304896 : ℚ) * n ^ 5 * k ^ 2 - (2056272 : ℚ) * n ^ 5 * k ^ 3 - (5139328 : ℚ) * n ^ 5 * k ^ 4 + (352 : ℚ) * n ^ 5 * k ^ 5
   + (1834432 : ℚ) * n ^ 5 * k ^ 6 + (482048 : ℚ) * n ^ 5 * k ^ 7 + (400848 : ℚ) * n ^ 6 * k + (1772512 : ℚ) * n ^ 6 * k ^ 2
   + (1878800 : ℚ) * n ^ 6 * k ^ 3 - (1096480 : ℚ) * n ^ 6 * k ^ 4 - (2279648 : ℚ) * n ^ 6 * k ^ 5 - (676032 : ℚ) * n ^ 6 * k ^ 6
   - (425712 : ℚ) * n ^ 7 * k - (1101520 : ℚ) * n ^ 7 * k ^ 2 - (74480 : ℚ) * n ^ 7 * k ^ 3 + (1101520 : ℚ) * n ^ 7 * k ^ 4
   + (500192 : ℚ) * n ^ 7 * k ^ 5 + (77616 : ℚ) * n ^ 8 * k + (155232 : ℚ) * n ^ 8 * k ^ 2 - (77616 : ℚ) * n ^ 8 * k ^ 3
   - (155232 : ℚ) * n ^ 8 * k ^ 4

private def G (n k : ℕ) : ℚ :=
  if 1 ≤ k ∧ 2 * k ≤ n ∧ 8 + 2 * k ≤ 3 * n then
    P (n : ℚ) (k : ℚ) * ((3 * n - 8 - 2 * k).factorial : ℚ) /
      (((n + 2).factorial : ℚ) * (n.factorial : ℚ) * ((n - 2 * k).factorial : ℚ))
  else 0

private lemma P_at_one (n : ℚ) : P n 1 = 0 := by
  unfold P; ring

private lemma G_at_one (n : ℕ) : G n 1 = 0 := by
  unfold G; split_ifs <;> simp [P_at_one]

private lemma G_at_top (n : ℕ) : G n (n / 2 + 1) = 0 := by
  unfold G
  rw [if_neg]; omega

private lemma zeil_poly_id (n m : ℚ) :
    (6 * (n + 2) * (n + 1) ^ 2) *
      (8 * m * (m + 1) * (3 * n - 1 - 2 * m) * (3 * n - 2 - 2 * m) * (3 * n - 3 - 2 * m) *
       (3 * n - 4 - 2 * m) * (3 * n - 5 - 2 * m) * (3 * n - 6 - 2 * m) *
       (3 * n - 7 - 2 * m) * (3 * n - 8 - 2 * m) * (3 * n - 9 - 2 * m))
    - ((n + 1) * (164 * n ^ 2 - 179 * n + 51)) *
      (8 * m * (m + 1) * (n + 2) * n * (n - 2 * m) *
       (3 * n - 4 - 2 * m) * (3 * n - 5 - 2 * m) * (3 * n - 6 - 2 * m) *
       (3 * n - 7 - 2 * m) * (3 * n - 8 - 2 * m) * (3 * n - 9 - 2 * m))
    + (46 * n ^ 3 - 609 * n ^ 2 + 812 * n + 12) *
      (8 * m * (m + 1) * (n + 2) * (n + 1) * n * (n - 1) * (n - 2 * m) * (n - 2 * m - 1) *
       (3 * n - 7 - 2 * m) * (3 * n - 8 - 2 * m) * (3 * n - 9 - 2 * m))
    + (12 * (3 * n - 4) * (2 * n - 5) * (3 * n - 5)) *
      (8 * m * (m + 1) * (n + 2) * (n + 1) * n * n * (n - 1) * (n - 2) *
       (n - 2 * m) * (n - 2 * m - 1) * (n - 2 * m - 2))
    = P n (m + 1) * (n - 2 * m) * (n - 2 * m - 1)
      - P n m * (3 * n - 8 - 2 * m) * (3 * n - 9 - 2 * m) := by
  unfold P; ring

private lemma fact_ratio (a k : ℕ) (h : k ≤ a) :
    (a.factorial : ℚ) = ((a - k).factorial : ℚ) * ∏ i ∈ Finset.range k, ((a : ℚ) - (i : ℚ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc]
    have h1 : a - k = (a - (k + 1)) + 1 := by omega
    have h2 := ih (by omega)
    rw [h2, h1, Nat.factorial_succ]
    push_cast
    rw [Nat.cast_sub (by omega : k + 1 ≤ a)]
    push_cast; ring

set_option maxHeartbeats 2000000 in
private lemma zeil_step (n : ℕ) (hn : 5 ≤ n) (m : ℕ) (hm1 : 1 ≤ m) (hm2 : 2 * m ≤ n) :
    (6 * ((n : ℚ) + 2) * ((n : ℚ) + 1) ^ 2) * F n m -
      ((n : ℚ) + 1) * (164 * (n : ℚ) ^ 2 - 179 * (n : ℚ) + 51) * F (n - 1) m +
      (46 * (n : ℚ) ^ 3 - 609 * (n : ℚ) ^ 2 + 812 * (n : ℚ) + 12) * F (n - 2) m +
      12 * (3 * (n : ℚ) - 4) * (2 * (n : ℚ) - 5) * (3 * (n : ℚ) - 5) * F (n - 3) m =
    G n (m + 1) - G n m := by
  let base : ℚ := ((3 * n - 10 - 2 * m).factorial : ℚ) /
    (((n + 2).factorial : ℚ) * (n.factorial : ℚ) * ((n - 2 * m).factorial : ℚ))
  have hden0 : ((n + 2).factorial : ℚ) * (n.factorial : ℚ) * ((n - 2 * m).factorial : ℚ) ≠ 0 := by positivity
  have hF0 : F n m = base * (8 * (m : ℚ) * ((m : ℚ) + 1) *
      (3 * (n : ℚ) - 1 - 2 * (m : ℚ)) * (3 * (n : ℚ) - 2 - 2 * (m : ℚ)) * (3 * (n : ℚ) - 3 - 2 * (m : ℚ)) *
      (3 * (n : ℚ) - 4 - 2 * (m : ℚ)) * (3 * (n : ℚ) - 5 - 2 * (m : ℚ)) * (3 * (n : ℚ) - 6 - 2 * (m : ℚ)) *
      (3 * (n : ℚ) - 7 - 2 * (m : ℚ)) * (3 * (n : ℚ) - 8 - 2 * (m : ℚ)) * (3 * (n : ℚ) - 9 - 2 * (m : ℚ))) := by
    unfold F; rw [if_pos ⟨hm1, hm2⟩]
    have hfr := fact_ratio (3 * n - 1 - 2 * m) 9 (by omega)
    have hsub : 3 * n - 1 - 2 * m - 9 = 3 * n - 10 - 2 * m := by omega
    rw [hsub] at hfr
    have hcast : ((3 * n - 1 - 2 * m : ℕ) : ℚ) = 3 * (n : ℚ) - 1 - 2 * (m : ℚ) := by
      rw [Nat.cast_sub (by omega : 2 * m ≤ 3 * n - 1), Nat.cast_sub (by omega : 1 ≤ 3 * n)]; push_cast; ring
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, hcast] at hfr
    dsimp only [base]; rw [div_mul_eq_mul_div, div_eq_div_iff hden0 hden0, hfr]; ring
  have hF1 : F (n - 1) m = base * (8 * (m : ℚ) * ((m : ℚ) + 1) *
      ((n : ℚ) + 2) * (n : ℚ) * ((n : ℚ) - 2 * (m : ℚ)) *
      (3 * (n : ℚ) - 4 - 2 * (m : ℚ)) * (3 * (n : ℚ) - 5 - 2 * (m : ℚ)) * (3 * (n : ℚ) - 6 - 2 * (m : ℚ)) *
      (3 * (n : ℚ) - 7 - 2 * (m : ℚ)) * (3 * (n : ℚ) - 8 - 2 * (m : ℚ)) * (3 * (n : ℚ) - 9 - 2 * (m : ℚ))) := by
    unfold F
    by_cases hle : 2 * m ≤ n - 1
    · rw [if_pos ⟨hm1, hle⟩]
      have hfr := fact_ratio (3 * (n - 1) - 1 - 2 * m) 6 (by omega)
      have hsub : 3 * (n - 1) - 1 - 2 * m - 6 = 3 * n - 10 - 2 * m := by omega
      rw [hsub] at hfr
      have hcast : ((3 * (n - 1) - 1 - 2 * m : ℕ) : ℚ) = 3 * (n : ℚ) - 4 - 2 * (m : ℚ) := by
        have : 3 * (n - 1) - 1 - 2 * m = 3 * n - (4 + 2 * m) := by omega
        rw [this, Nat.cast_sub (by omega)]; push_cast; ring
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, hcast] at hfr
      have ha2 : ((n + 2).factorial : ℚ) = ((n : ℚ) + 2) * ((n - 1 + 2).factorial : ℚ) := by
        have := fact_ratio (n + 2) 1 (by omega)
        have hs : n + 2 - 1 = n - 1 + 2 := by omega
        rw [hs] at this; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at this
        push_cast at this; linarith
      have hn1 : (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
        have := fact_ratio n 1 (by omega)
        simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at this
        push_cast at this; linarith
      have hm_f : ((n - 2 * m).factorial : ℚ) = ((n : ℚ) - 2 * (m : ℚ)) * ((n - 1 - 2 * m).factorial : ℚ) := by
        have := fact_ratio (n - 2 * m) 1 (by omega)
        have hs : n - 2 * m - 1 = n - 1 - 2 * m := by omega
        rw [hs] at this; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at this
        rw [Nat.cast_sub hm2] at this; push_cast at this; linarith
      have hden1 : ((n - 1 + 2).factorial : ℚ) * ((n - 1).factorial : ℚ) * ((n - 1 - 2 * m).factorial : ℚ) ≠ 0 := by positivity
      dsimp only [base]; rw [div_mul_eq_mul_div, div_eq_div_iff hden1 hden0, hfr, ha2, hn1, hm_f]; ring
    · rw [if_neg (by omega)]
      have heq : (n : ℚ) = 2 * (m : ℚ) := by exact_mod_cast (by omega : n = 2 * m)
      rw [heq]; ring
  have hF2 : F (n - 2) m = base * (8 * (m : ℚ) * ((m : ℚ) + 1) *
      ((n : ℚ) + 2) * ((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2 * (m : ℚ)) * ((n : ℚ) - 2 * (m : ℚ) - 1) *
      (3 * (n : ℚ) - 7 - 2 * (m : ℚ)) * (3 * (n : ℚ) - 8 - 2 * (m : ℚ)) * (3 * (n : ℚ) - 9 - 2 * (m : ℚ))) := by
    unfold F
    by_cases hle : 2 * m ≤ n - 2
    · rw [if_pos ⟨hm1, hle⟩]
      have hfr := fact_ratio (3 * (n - 2) - 1 - 2 * m) 3 (by omega)
      have hsub : 3 * (n - 2) - 1 - 2 * m - 3 = 3 * n - 10 - 2 * m := by omega
      rw [hsub] at hfr
      have hcast : ((3 * (n - 2) - 1 - 2 * m : ℕ) : ℚ) = 3 * (n : ℚ) - 7 - 2 * (m : ℚ) := by
        have : 3 * (n - 2) - 1 - 2 * m = 3 * n - (7 + 2 * m) := by omega
        rw [this, Nat.cast_sub (by omega)]; push_cast; ring
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, hcast] at hfr
      have ha2 : ((n + 2).factorial : ℚ) = ((n : ℚ) + 2) * ((n : ℚ) + 1) * ((n - 2 + 2).factorial : ℚ) := by
        have := fact_ratio (n + 2) 2 (by omega)
        have hs : n + 2 - 2 = n - 2 + 2 := by omega
        rw [hs] at this; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at this
        push_cast at this; linarith
      have hn2 : (n.factorial : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n - 2).factorial : ℚ) := by
        have := fact_ratio n 2 (by omega)
        simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at this
        push_cast at this; linarith
      have hm_f : ((n - 2 * m).factorial : ℚ) = ((n : ℚ) - 2 * (m : ℚ)) * ((n : ℚ) - 2 * (m : ℚ) - 1) * ((n - 2 - 2 * m).factorial : ℚ) := by
        have := fact_ratio (n - 2 * m) 2 (by omega)
        have hs : n - 2 * m - 2 = n - 2 - 2 * m := by omega
        rw [hs] at this; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at this
        rw [Nat.cast_sub hm2] at this; push_cast at this; linarith
      have hden2 : ((n - 2 + 2).factorial : ℚ) * ((n - 2).factorial : ℚ) * ((n - 2 - 2 * m).factorial : ℚ) ≠ 0 := by positivity
      dsimp only [base]; rw [div_mul_eq_mul_div, div_eq_div_iff hden2 hden0, hfr, ha2, hn2, hm_f]; ring
    · rw [if_neg (by omega)]
      have hcases : n = 2 * m ∨ n = 2 * m + 1 := by omega
      rcases hcases with heq | heq
      · have hq : (n : ℚ) = 2 * (m : ℚ) := by exact_mod_cast heq
        rw [hq]; ring
      · have hq : (n : ℚ) = 2 * (m : ℚ) + 1 := by exact_mod_cast heq
        rw [hq]; ring
  have hF3 : F (n - 3) m = base * (8 * (m : ℚ) * ((m : ℚ) + 1) *
      ((n : ℚ) + 2) * ((n : ℚ) + 1) * (n : ℚ) * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) *
      ((n : ℚ) - 2 * (m : ℚ)) * ((n : ℚ) - 2 * (m : ℚ) - 1) * ((n : ℚ) - 2 * (m : ℚ) - 2)) := by
    unfold F
    by_cases hle : 2 * m ≤ n - 3
    · rw [if_pos ⟨hm1, hle⟩]
      have heq_f : 3 * (n - 3) - 1 - 2 * m = 3 * n - 10 - 2 * m := by omega
      have ha3 : ((n + 2).factorial : ℚ) = ((n : ℚ) + 2) * ((n : ℚ) + 1) * (n : ℚ) * ((n - 3 + 2).factorial : ℚ) := by
        have := fact_ratio (n + 2) 3 (by omega)
        have hs : n + 2 - 3 = n - 3 + 2 := by omega
        rw [hs] at this; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at this
        push_cast at this; linarith
      have hn3 : (n.factorial : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n - 3).factorial : ℚ) := by
        have := fact_ratio n 3 (by omega)
        simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at this
        push_cast at this; linarith
      have hm_f : ((n - 2 * m).factorial : ℚ) = ((n : ℚ) - 2 * (m : ℚ)) * ((n : ℚ) - 2 * (m : ℚ) - 1) * ((n : ℚ) - 2 * (m : ℚ) - 2) * ((n - 3 - 2 * m).factorial : ℚ) := by
        have := fact_ratio (n - 2 * m) 3 (by omega)
        have hs : n - 2 * m - 3 = n - 3 - 2 * m := by omega
        rw [hs] at this; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at this
        rw [Nat.cast_sub hm2] at this; push_cast at this; linarith
      have hden3 : ((n - 3 + 2).factorial : ℚ) * ((n - 3).factorial : ℚ) * ((n - 3 - 2 * m).factorial : ℚ) ≠ 0 := by positivity
      dsimp only [base]; rw [div_mul_eq_mul_div, div_eq_div_iff hden3 hden0, heq_f, ha3, hn3, hm_f]; ring
    · rw [if_neg (by omega)]
      have hcases : n = 2 * m ∨ n = 2 * m + 1 ∨ n = 2 * m + 2 := by omega
      rcases hcases with heq | heq | heq
      · have hq : (n : ℚ) = 2 * (m : ℚ) := by exact_mod_cast heq
        rw [hq]; ring
      · have hq : (n : ℚ) = 2 * (m : ℚ) + 1 := by exact_mod_cast heq
        rw [hq]; ring
      · have hq : (n : ℚ) = 2 * (m : ℚ) + 2 := by exact_mod_cast heq
        rw [hq]; ring
  have hG1 : G n (m + 1) = base * (P (n : ℚ) ((m : ℚ) + 1) * ((n : ℚ) - 2 * (m : ℚ)) * ((n : ℚ) - 2 * (m : ℚ) - 1)) := by
    unfold G
    by_cases hle : 2 * (m + 1) ≤ n
    · rw [if_pos ⟨by omega, hle, by omega⟩]
      have heq_f : 3 * n - 8 - 2 * (m + 1) = 3 * n - 10 - 2 * m := by omega
      have hm_f : ((n - 2 * m).factorial : ℚ) = ((n : ℚ) - 2 * (m : ℚ)) * ((n : ℚ) - 2 * (m : ℚ) - 1) * ((n - 2 * (m + 1)).factorial : ℚ) := by
        have := fact_ratio (n - 2 * m) 2 (by omega)
        have hs : n - 2 * m - 2 = n - 2 * (m + 1) := by omega
        rw [hs] at this; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at this
        rw [Nat.cast_sub hm2] at this; push_cast at this; linarith
      have hden' : ((n + 2).factorial : ℚ) * (n.factorial : ℚ) * ((n - 2 * (m + 1)).factorial : ℚ) ≠ 0 := by positivity
      dsimp only [base]; rw [div_mul_eq_mul_div, div_eq_div_iff hden' hden0, heq_f, hm_f]; push_cast; ring
    · rw [if_neg (by omega)]
      have hcases : n = 2 * m ∨ n = 2 * m + 1 := by omega
      rcases hcases with heq | heq
      · have hq : (n : ℚ) = 2 * (m : ℚ) := by exact_mod_cast heq
        rw [hq]; ring
      · have hq : (n : ℚ) = 2 * (m : ℚ) + 1 := by exact_mod_cast heq
        rw [hq]; ring
  have hG0 : G n m = base * (P (n : ℚ) (m : ℚ) * (3 * (n : ℚ) - 8 - 2 * (m : ℚ)) * (3 * (n : ℚ) - 9 - 2 * (m : ℚ))) := by
    unfold G
    rw [if_pos ⟨hm1, hm2, by omega⟩]
    have hfr := fact_ratio (3 * n - 8 - 2 * m) 2 (by omega)
    have hs : 3 * n - 8 - 2 * m - 2 = 3 * n - 10 - 2 * m := by omega
    rw [hs] at hfr
    have hcast : ((3 * n - 8 - 2 * m : ℕ) : ℚ) = 3 * (n : ℚ) - 8 - 2 * (m : ℚ) := by
      have : 3 * n - 8 - 2 * m = 3 * n - (8 + 2 * m) := by omega
      rw [this, Nat.cast_sub (by omega)]; push_cast; ring
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, hcast] at hfr
    dsimp only [base]; rw [div_mul_eq_mul_div, div_eq_div_iff hden0 hden0, hfr]; ring
  rw [hF0, hF1, hF2, hF3, hG1, hG0]
  have hid := zeil_poly_id (n : ℚ) (m : ℚ)
  calc _ = base * (
      (6 * ((n : ℚ) + 2) * ((n : ℚ) + 1) ^ 2) *
        (8 * (m : ℚ) * ((m : ℚ) + 1) * (3 * (n : ℚ) - 1 - 2 * (m : ℚ)) * (3 * (n : ℚ) - 2 - 2 * (m : ℚ)) * (3 * (n : ℚ) - 3 - 2 * (m : ℚ)) *
         (3 * (n : ℚ) - 4 - 2 * (m : ℚ)) * (3 * (n : ℚ) - 5 - 2 * (m : ℚ)) * (3 * (n : ℚ) - 6 - 2 * (m : ℚ)) *
         (3 * (n : ℚ) - 7 - 2 * (m : ℚ)) * (3 * (n : ℚ) - 8 - 2 * (m : ℚ)) * (3 * (n : ℚ) - 9 - 2 * (m : ℚ)))
      - (((n : ℚ) + 1) * (164 * (n : ℚ) ^ 2 - 179 * (n : ℚ) + 51)) *
        (8 * (m : ℚ) * ((m : ℚ) + 1) * ((n : ℚ) + 2) * (n : ℚ) * ((n : ℚ) - 2 * (m : ℚ)) *
         (3 * (n : ℚ) - 4 - 2 * (m : ℚ)) * (3 * (n : ℚ) - 5 - 2 * (m : ℚ)) * (3 * (n : ℚ) - 6 - 2 * (m : ℚ)) *
         (3 * (n : ℚ) - 7 - 2 * (m : ℚ)) * (3 * (n : ℚ) - 8 - 2 * (m : ℚ)) * (3 * (n : ℚ) - 9 - 2 * (m : ℚ)))
      + (46 * (n : ℚ) ^ 3 - 609 * (n : ℚ) ^ 2 + 812 * (n : ℚ) + 12) *
        (8 * (m : ℚ) * ((m : ℚ) + 1) * ((n : ℚ) + 2) * ((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2 * (m : ℚ)) * ((n : ℚ) - 2 * (m : ℚ) - 1) *
         (3 * (n : ℚ) - 7 - 2 * (m : ℚ)) * (3 * (n : ℚ) - 8 - 2 * (m : ℚ)) * (3 * (n : ℚ) - 9 - 2 * (m : ℚ)))
      + (12 * (3 * (n : ℚ) - 4) * (2 * (n : ℚ) - 5) * (3 * (n : ℚ) - 5)) *
        (8 * (m : ℚ) * ((m : ℚ) + 1) * ((n : ℚ) + 2) * ((n : ℚ) + 1) * (n : ℚ) * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) *
         ((n : ℚ) - 2 * (m : ℚ)) * ((n : ℚ) - 2 * (m : ℚ) - 1) * ((n : ℚ) - 2 * (m : ℚ) - 2))) := by ring
    _ = base * (P (n : ℚ) ((m : ℚ) + 1) * ((n : ℚ) - 2 * (m : ℚ)) * ((n : ℚ) - 2 * (m : ℚ) - 1)
          - P (n : ℚ) (m : ℚ) * (3 * (n : ℚ) - 8 - 2 * (m : ℚ)) * (3 * (n : ℚ) - 9 - 2 * (m : ℚ))) := by rw [hid]
    _ = _ := by ring

private lemma a_sum_extend (k M : ℕ) (hk : 1 ≤ k) (hM : k / 2 ≤ M) :
    (a k : ℚ) = ∑ m ∈ Finset.Icc 1 M, F k m := by
  rw [a_eq_sum_F k hk]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hM) fun m hm hnot => ?_
  rw [Finset.mem_Icc] at hm hnot
  unfold F; rw [if_neg]; omega

private lemma sum_Icc_telescope (f : ℕ → ℚ) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (f (m + 1) - f m) = f (M + 1) - f 1 := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hsplit : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih]; ring

private lemma proof_main : type_of% @OMA.S_oeis_a011553.main := by
  intro n hn
  suffices hq :
      6 * ((n : ℚ) + 2) * ((n : ℚ) + 1) ^ 2 * (a n : ℚ) -
        ((n : ℚ) + 1) * (164 * (n : ℚ) ^ 2 - 179 * (n : ℚ) + 51) * (a (n - 1) : ℚ) +
        (46 * (n : ℚ) ^ 3 - 609 * (n : ℚ) ^ 2 + 812 * (n : ℚ) + 12) * (a (n - 2) : ℚ) +
        12 * (3 * (n : ℚ) - 4) * (2 * (n : ℚ) - 5) * (3 * (n : ℚ) - 5) * (a (n - 3) : ℚ) = 0 by
    exact_mod_cast hq
  by_cases hn4 : n = 4
  · subst hn4
    have ha1 : (a 1 : ℚ) = 0 := by rw [a_eq_sum_F 1 (by omega)]; simp
    have ha2 : (a 2 : ℚ) = 2 := by rw [a_eq_sum_F 2 (by omega)]; norm_num [F, Nat.factorial]
    have ha3 : (a 3 : ℚ) = 16 := by rw [a_eq_sum_F 3 (by omega)]; norm_num [F, Nat.factorial]
    have ha4 : (a 4 : ℚ) = 182 := by
      rw [a_eq_sum_F 4 (by omega)]
      have hI : Finset.Icc 1 (4 / 2) = {1, 2} := by decide
      rw [hI, Finset.sum_pair (by decide)]; norm_num [F, Nat.factorial]
    norm_num [ha1, ha2, ha3, ha4]
  · have hn5 : 5 ≤ n := by omega
    rw [a_sum_extend n (n / 2) (by omega) le_rfl,
        a_sum_extend (n - 1) (n / 2) (by omega) (by omega),
        a_sum_extend (n - 2) (n / 2) (by omega) (by omega),
        a_sum_extend (n - 3) (n / 2) (by omega) (by omega)]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hcongr : ∑ m ∈ Finset.Icc 1 (n / 2),
        (6 * ((n : ℚ) + 2) * ((n : ℚ) + 1) ^ 2 * F n m -
          ((n : ℚ) + 1) * (164 * (n : ℚ) ^ 2 - 179 * (n : ℚ) + 51) * F (n - 1) m +
          (46 * (n : ℚ) ^ 3 - 609 * (n : ℚ) ^ 2 + 812 * (n : ℚ) + 12) * F (n - 2) m +
          12 * (3 * (n : ℚ) - 4) * (2 * (n : ℚ) - 5) * (3 * (n : ℚ) - 5) * F (n - 3) m) =
        ∑ m ∈ Finset.Icc 1 (n / 2), (G n (m + 1) - G n m) :=
      Finset.sum_congr rfl fun m hm => by
        rw [Finset.mem_Icc] at hm
        exact zeil_step n hn5 m hm.1 (by omega)
    rw [hcongr, sum_Icc_telescope (G n) (n / 2), G_at_top, G_at_one, sub_self]

end OMA.P_oeis_a011553

theorem OMA.solution : type_of% @OMA.S_oeis_a011553.main :=
  OMA.P_oeis_a011553.proof_main
