import OMAStatements.S_mo_322012

/-!
# Proof of Primary Decomposition for Noetherian Schemes (MO 322012)

Complete proof of `OMA.S_mo_322012.main`:
1. Global existence via Noetherian maximality (`acc_max`) for each `xᵢ ∈ Ass(O_X)`,
   plus compatibility with restriction to every open (in particular affine open) `U ⊆ X`.
2. First Uniqueness Theorem via `ass_inf_embed` and the Second Isomorphism Theorem
   `ass_inf_sup`.
3. Second Uniqueness Theorem for isolated associated points via stalk localization
   `locEq` and `locEq_iff_no_ass_gen`.
-/

namespace OMA.S_mo_322012

private theorem list_getElem_inj {α : Type} :
    ∀ (l : List α), ListNoDup l → ∀ (i j : Fin l.length), l[i] = l[j] → i = j
  | [], _, i, _ => fun _ => i.elim0
  | a :: t, ⟨hna, hnd⟩, i, j => by
    revert j
    refine Fin.cases ?_ ?_ i
    · intro j
      refine Fin.cases ?_ ?_ j
      · intro _; rfl
      · intro j' hij
        have hmem : t[j'] ∈ t := List.getElem_mem j'.isLt
        have heq : a = t[j'] := hij
        exact False.elim (hna (heq ▸ hmem))
    · intro i' j
      refine Fin.cases ?_ ?_ j
      · intro hij
        have hmem : t[i'] ∈ t := List.getElem_mem i'.isLt
        have heq : t[i'] = a := hij
        exact False.elim (hna (heq ▸ hmem))
      · intro j' hij
        have hsub : t[i'] = t[j'] := hij
        exact congrArg Fin.succ (list_getElem_inj t hnd i' j' hsub)

private theorem list_mem_iff_exists_fin {α : Type} :
    ∀ (l : List α) (x : α), x ∈ l ↔ ∃ i : Fin l.length, l[i] = x
  | [], _ => ⟨(fun h => nomatch h), (fun ⟨i, _⟩ => i.elim0)⟩
  | a :: t, x => by
    constructor
    · intro h
      cases h with
      | head => exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
      | tail _ ht =>
        obtain ⟨i, hi⟩ := (list_mem_iff_exists_fin t x).mp ht
        exact ⟨i.succ, hi⟩
    · intro ⟨i, hi⟩
      revert hi
      refine Fin.cases ?_ ?_ i
      · intro hi
        have heq : a = x := hi
        rw [← heq]
        exact List.Mem.head t
      · intro i' hi
        have hi' : t[i'] = x := hi
        exact List.Mem.tail a ((list_mem_iff_exists_fin t x).mpr ⟨i', hi'⟩)

private theorem fin_choice {α : Type} :
    ∀ {n : Nat} (P : Fin n → α → Prop), (∀ i, ∃ a, P i a) → ∃ f : Fin n → α, ∀ i, P i (f i)
  | 0, _, _ => ⟨fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, P, h => by
    obtain ⟨f0, hf0⟩ := fin_choice (fun i : Fin n => P i.castSucc) (fun i => h i.castSucc)
    obtain ⟨a, ha⟩ := h (Fin.last n)
    refine ⟨Fin.lastCases a f0, ?_⟩
    intro i
    refine Fin.lastCases ?_ ?_ i
    · dsimp only
      rw [Fin.lastCases_last]
      exact ha
    · intro j
      dsimp only
      rw [Fin.lastCases_castSucc]
      exact hf0 j

private theorem inf_top_left (S : NoetherianScheme) (I : S.Ideal) :
    S.inf S.top I = I :=
  S.le_antisymm (S.inf_le_right S.top I) (S.le_inf (S.le_top I) (S.le_refl I))

private theorem sup_self (S : NoetherianScheme) (I : S.Ideal) :
    S.sup I I = I :=
  S.le_antisymm (S.sup_le (S.le_refl I) (S.le_refl I)) (S.le_sup_left I I)

private theorem finInf_le (S : NoetherianScheme) :
    ∀ {n : Nat} (f : Fin n → S.Ideal) (i : Fin n),
      S.le (finInf S.inf S.top f) (f i)
  | 0, _, i => i.elim0
  | _ + 1, f, i => by
    refine Fin.lastCases ?_ ?_ i
    · exact S.inf_le_right _ _
    · intro j
      exact S.le_trans (S.inf_le_left _ _) (finInf_le S (fun k => f k.castSucc) j)

private theorem le_finInf (S : NoetherianScheme) :
    ∀ {n : Nat} (K : S.Ideal) (f : Fin n → S.Ideal),
      (∀ i, S.le K (f i)) → S.le K (finInf S.inf S.top f)
  | 0, K, _, _ => S.le_top K
  | _ + 1, K, f, h =>
    S.le_inf (le_finInf S K (fun j => f j.castSucc) (fun j => h j.castSucc)) (h (Fin.last _))

private theorem finInf_top (S : NoetherianScheme) :
    ∀ (n : Nat), finInf S.inf S.top (fun _ : Fin n => S.top) = S.top
  | 0 => rfl
  | n + 1 => by
    show S.inf (finInf S.inf S.top (fun _ : Fin n => S.top)) S.top = S.top
    rw [finInf_top S n]
    exact inf_top_left S S.top

private theorem finInfWhere_inf_eq (S : NoetherianScheme) {n : Nat}
    (f : Fin n → S.Ideal) (k : Fin n) :
    S.inf (finInfWhere S.inf S.top (fun i => i ≠ k) f) (f k) = finInf S.inf S.top f := by
  apply S.le_antisymm
  · apply le_finInf S
    intro i
    by_cases hik : i = k
    · rw [hik]
      exact S.inf_le_right _ _
    · have hle : S.le (finInfWhere S.inf S.top (fun j => j ≠ k) f)
          (if i ≠ k then f i else S.top) :=
        finInf_le S (fun j => if j ≠ k then f j else S.top) i
      rw [if_pos hik] at hle
      exact S.le_trans (S.inf_le_left _ _) hle
  · apply S.le_inf
    · apply le_finInf S
      intro i
      by_cases hik : i = k
      · rw [if_neg (fun hne => hne hik)]
        exact S.le_top _
      · rw [if_pos hik]
        exact finInf_le S f i
    · exact finInf_le S f k

private theorem ass_finInf_top (S : NoetherianScheme) :
    ∀ {n : Nat} (f : Fin n → S.Ideal) (x : S.Pt),
      S.Ass (finInf S.inf S.top f) S.top x → ∃ i : Fin n, S.Ass (f i) S.top x
  | 0, _, x, hx =>
    False.elim (((S.ass_empty_iff_eq (S.le_refl S.top)).mpr rfl) x hx)
  | _ + 1, f, x, hx => by
    have hsplit := S.ass_inf_embed (S.le_top _) (S.le_top _) hx
    cases hsplit with
    | inl h1 =>
      obtain ⟨j, hj⟩ := ass_finInf_top S (fun k => f k.castSucc) x h1
      exact ⟨j.castSucc, hj⟩
    | inr h2 =>
      exact ⟨Fin.last _, h2⟩

private theorem locEq_finInf (S : NoetherianScheme) (x : S.Pt) :
    ∀ {n : Nat} (f g : Fin n → S.Ideal),
      (∀ i, S.locEq x (f i) (g i)) →
      S.locEq x (finInf S.inf S.top f) (finInf S.inf S.top g)
  | 0, _, _, _ => S.locEq_refl x S.top
  | _ + 1, f, g, h =>
    S.locEq_inf
      (locEq_finInf S x (fun j => f j.castSucc) (fun j => g j.castSucc) (fun j => h j.castSucc))
      (h (Fin.last _))

/-- First Uniqueness Theorem: the associated points of any minimal primary
decomposition of `bot` are precisely `Ass(O_X)`. -/
private theorem first_uniqueness (S : NoetherianScheme) (D : MinimalPrimaryDecomp S) (x : S.Pt) :
    (∃ i : Fin D.n, D.pts i = x) ↔ S.Ass S.bot S.top x := by
  constructor
  · intro ⟨k, hk⟩
    let J := finInfWhere S.inf S.top (fun i => i ≠ k) D.ideals
    have hne : S.bot ≠ J := fun h => D.irredundant k h.symm
    have hnotall : ¬ ∀ y, ¬ S.Ass S.bot J y := fun hall =>
      hne ((S.ass_empty_iff_eq (S.bot_le J)).mp hall)
    have hex : ∃ y, S.Ass S.bot J y :=
      Classical.byContradiction fun hno => hnotall fun y hy => hno ⟨y, hy⟩
    obtain ⟨y, hy⟩ := hex
    have hy_top : S.Ass S.bot S.top y :=
      S.ass_mono_sub (S.bot_le J) (S.le_top J) hy
    have hinf : S.inf J (D.ideals k) = S.bot := by
      calc S.inf J (D.ideals k)
          = finInf S.inf S.top D.ideals := finInfWhere_inf_eq S D.ideals k
        _ = S.bot := D.inf_eq_bot
    have hy_inf : S.Ass (S.inf J (D.ideals k)) J y := hinf.symm ▸ hy
    have hy_sup : S.Ass (D.ideals k) (S.sup J (D.ideals k)) y :=
      S.ass_inf_sup hy_inf
    have hy_k : S.Ass (D.ideals k) S.top y :=
      S.ass_mono_sub (S.le_sup_right J (D.ideals k)) (S.le_top _) hy_sup
    have hy_eq : y = D.pts k := (D.primary k y).mp hy_k
    rw [← hk, ← hy_eq]
    exact hy_top
  · intro hx
    have hx' : S.Ass (finInf S.inf S.top D.ideals) S.top x := D.inf_eq_bot.symm ▸ hx
    obtain ⟨i, hi⟩ := ass_finInf_top S D.ideals x hx'
    exact ⟨i, ((D.primary i x).mp hi).symm⟩

/-- Every global minimal primary decomposition restricts to a minimal primary
decomposition on any open subset `U` (after discarding terms with `I_i|_U = O_U`). -/
private theorem decomp_on_open (S : NoetherianScheme) (D : MinimalPrimaryDecomp S) (U : S.Open) :
    IsMinimalPrimaryDecompOn S U D.ideals D.pts := by
  have htriv : ∀ i, S.eqOn U (D.ideals i) S.top ↔ ¬ S.memOpen (D.pts i) U := by
    intro i
    rw [S.eqOn_iff_no_ass_in (S.le_top (D.ideals i))]
    constructor
    · intro h hmem
      exact h (D.pts i) hmem ((D.primary i (D.pts i)).mpr rfl)
    · intro hnot z hz hass
      have hzeq : z = D.pts i := (D.primary i z).mp hass
      exact hnot (hzeq ▸ hz)
  refine ⟨htriv, ?_, ?_, ?_, ?_⟩
  · intro i hnt
    have hmem : S.memOpen (D.pts i) U :=
      Classical.byContradiction fun hnot => hnt ((htriv i).mpr hnot)
    exact ⟨hmem, fun z _ => D.primary i z⟩
  · intro i j _ _ hij
    exact D.pts_inj i j hij
  · rw [D.inf_eq_bot]
    exact S.eqOn_refl U S.bot
  · intro k hnt heq
    have hmem : S.memOpen (D.pts k) U :=
      Classical.byContradiction fun hnot => hnt ((htriv k).mpr hnot)
    let J := finInfWhere S.inf S.top (fun i => i ≠ k) D.ideals
    have hno_ass_J : ¬ S.Ass S.bot J (D.pts k) :=
      (S.eqOn_iff_no_ass_in (S.bot_le J)).mp (S.eqOn_symm heq) (D.pts k) hmem
    have htop_k : S.Ass S.bot S.top (D.pts k) :=
      (first_uniqueness S D (D.pts k)).mp ⟨k, rfl⟩
    have hJ_top : S.Ass J S.top (D.pts k) := by
      cases S.ass_ses (S.bot_le J) (S.le_top J) htop_k with
      | inl h => exact False.elim (hno_ass_J h)
      | inr h => exact h
    obtain ⟨j, hj⟩ := ass_finInf_top S (fun i => if i ≠ k then D.ideals i else S.top) (D.pts k) hJ_top
    by_cases hjk : j = k
    · rw [if_neg (fun hne => hne hjk)] at hj
      exact ((S.ass_empty_iff_eq (S.le_refl S.top)).mpr rfl) (D.pts k) hj
    · rw [if_pos hjk] at hj
      have hpeq : D.pts k = D.pts j := (D.primary j (D.pts k)).mp hj
      exact hjk (D.pts_inj j k hpeq.symm)

/-- Existence of a global minimal primary decomposition on any Noetherian scheme. -/
private theorem exists_primary_decomp (S : NoetherianScheme) :
    ∃ D : MinimalPrimaryDecomp S,
      ∀ U : S.Open, S.IsAffine U → IsMinimalPrimaryDecompOn S U D.ideals D.pts := by
  let n := S.assTopList.length
  let pts : Fin n → S.Pt := fun i => S.assTopList[i]
  have hpts_inj : ∀ i j, pts i = pts j → i = j :=
    list_getElem_inj S.assTopList S.assTopList_nodup
  have hpts_ass : ∀ i, S.Ass S.bot S.top (pts i) := fun i =>
    (S.assTopList_spec (pts i)).mp (List.getElem_mem i.isLt)
  have hmax_exists : ∀ i : Fin n,
      ∃ M : S.Ideal, ¬ S.Ass S.bot M (pts i) ∧
        ∀ K : S.Ideal, ¬ S.Ass S.bot K (pts i) → S.le M K → K = M := by
    intro i
    apply S.acc_max (fun I => ¬ S.Ass S.bot I (pts i))
    exact ⟨S.bot, ((S.ass_empty_iff_eq (S.le_refl S.bot)).mpr rfl) (pts i)⟩
  obtain ⟨ideals, hideals⟩ := fin_choice
    (fun i M => ¬ S.Ass S.bot M (pts i) ∧
      ∀ K : S.Ideal, ¬ S.Ass S.bot K (pts i) → S.le M K → K = M)
    hmax_exists
  have hprim : ∀ i, IsPrimary S (ideals i) (pts i) := by
    intro i z
    have hnot := (hideals i).1
    have hmax := (hideals i).2
    constructor
    · intro hz
      apply Classical.byContradiction
      intro hne
      obtain ⟨K, hIK, hKtop, hneIK, hAssK⟩ := S.ass_witness_sub (S.le_top (ideals i)) hz
      have hnotK : ¬ S.Ass S.bot K (pts i) := by
        intro hK
        cases S.ass_ses (S.bot_le (ideals i)) hIK hK with
        | inl h1 => exact hnot h1
        | inr h2 => exact hne ((hAssK (pts i)).mp h2).symm
      have hKeq : K = ideals i := hmax K hnotK hIK
      exact hneIK hKeq.symm
    · intro hzeq
      rw [hzeq]
      cases S.ass_ses (S.bot_le (ideals i)) (S.le_top (ideals i)) (hpts_ass i) with
      | inl h1 => exact False.elim (hnot h1)
      | inr h2 => exact h2
  have hinf_bot : finInf S.inf S.top ideals = S.bot := by
    let J := finInf S.inf S.top ideals
    have hno : ∀ x, ¬ S.Ass S.bot J x := by
      intro x hx
      have hx_top : S.Ass S.bot S.top x := S.ass_mono_sub (S.bot_le J) (S.le_top J) hx
      obtain ⟨i, hi⟩ := (list_mem_iff_exists_fin S.assTopList x).mp ((S.assTopList_spec x).mpr hx_top)
      have hx_i : S.Ass S.bot (ideals i) x := S.ass_mono_sub (S.bot_le J) (finInf_le S ideals i) hx
      rw [← hi] at hx_i
      exact (hideals i).1 hx_i
    exact ((S.ass_empty_iff_eq (S.bot_le J)).mp hno).symm
  have hirred : ∀ k : Fin n, finInfWhere S.inf S.top (fun i => i ≠ k) ideals ≠ S.bot := by
    intro k hbot
    have htop_k : S.Ass (finInfWhere S.inf S.top (fun i => i ≠ k) ideals) S.top (pts k) :=
      hbot.symm ▸ hpts_ass k
    obtain ⟨j, hj⟩ := ass_finInf_top S (fun i => if i ≠ k then ideals i else S.top) (pts k) htop_k
    by_cases hjk : j = k
    · rw [if_neg (fun hne => hne hjk)] at hj
      exact ((S.ass_empty_iff_eq (S.le_refl S.top)).mpr rfl) (pts k) hj
    · rw [if_pos hjk] at hj
      have hpeq : pts k = pts j := (hprim j (pts k)).mp hj
      exact hjk (hpts_inj j k hpeq.symm)
  let D : MinimalPrimaryDecomp S :=
    { n := n
      ideals := ideals
      pts := pts
      primary := hprim
      pts_inj := hpts_inj
      inf_eq_bot := hinf_bot
      irredundant := hirred }
  exact ⟨D, fun U _ => decomp_on_open S D U⟩

/-- For an isolated associated point `x ∈ Ass(O_X)`, the `x`-primary component agrees
with `bot` at the stalk of `x`. -/
private theorem locEq_bot_isolated (S : NoetherianScheme) (x : S.Pt)
    (hx : IsIsolatedAss S x) (D : MinimalPrimaryDecomp S) (i : Fin D.n) (hi : D.pts i = x) :
    S.locEq x S.bot (D.ideals i) := by
  have hother : ∀ j : Fin D.n,
      S.locEq x (if j ≠ i then D.ideals j else S.top) S.top := by
    intro j
    by_cases hji : j = i
    · rw [if_neg (fun hne => hne hji)]
      exact S.locEq_refl x S.top
    · rw [if_pos hji]
      apply (S.locEq_iff_no_ass_gen (S.le_top (D.ideals j))).mpr
      intro y hy hspec
      have hy_eq : y = D.pts j := (D.primary j y).mp hy
      have hj_ass : S.Ass S.bot S.top (D.pts j) :=
        (first_uniqueness S D (D.pts j)).mp ⟨j, rfl⟩
      have hpt_eq : D.pts j = x := hx.2 (D.pts j) hj_ass (hy_eq ▸ hspec)
      exact hji (D.pts_inj j i (hpt_eq.trans hi.symm))
  have hwhere : S.locEq x (finInfWhere S.inf S.top (fun j => j ≠ i) D.ideals) S.top := by
    have h := locEq_finInf S x (fun j => if j ≠ i then D.ideals j else S.top) (fun _ => S.top) hother
    rw [finInf_top S D.n] at h
    exact h
  have hinf := S.locEq_inf hwhere (S.locEq_refl x (D.ideals i))
  rw [finInfWhere_inf_eq S D.ideals i, D.inf_eq_bot, inf_top_left S (D.ideals i)] at hinf
  exact hinf

/-- Second Uniqueness Theorem: for any isolated `x ∈ Ass(O_X)`, the `x`-primary
component is independent of the choice of minimal primary decomposition. -/
private theorem second_uniqueness (S : NoetherianScheme) (x : S.Pt) (hx : IsIsolatedAss S x)
    (D1 D2 : MinimalPrimaryDecomp S) (i1 : Fin D1.n) (i2 : Fin D2.n)
    (h1 : D1.pts i1 = x) (h2 : D2.pts i2 = x) :
    D1.ideals i1 = D2.ideals i2 := by
  have hloc1 : S.locEq x S.bot (D1.ideals i1) := locEq_bot_isolated S x hx D1 i1 h1
  have hloc2 : S.locEq x S.bot (D2.ideals i2) := locEq_bot_isolated S x hx D2 i2 h2
  have hloc12 : S.locEq x (D1.ideals i1) (D2.ideals i2) :=
    S.locEq_trans (S.locEq_symm hloc1) hloc2
  let K := S.sup (D1.ideals i1) (D2.ideals i2)
  have hloc1K : S.locEq x (D1.ideals i1) K := by
    have h := S.locEq_sup (S.locEq_refl x (D1.ideals i1)) hloc12
    rw [sup_self S (D1.ideals i1)] at h
    exact h
  have hloc2K : S.locEq x (D2.ideals i2) K := by
    have h := S.locEq_sup (S.locEq_symm hloc12) (S.locEq_refl x (D2.ideals i2))
    rw [sup_self S (D2.ideals i2)] at h
    exact h
  have h1eqK : D1.ideals i1 = K := by
    apply (S.ass_empty_iff_eq (S.le_sup_left (D1.ideals i1) (D2.ideals i2))).mp
    intro y hy
    have hy_top : S.Ass (D1.ideals i1) S.top y :=
      S.ass_mono_sub (S.le_sup_left _ _) (S.le_top K) hy
    have hyx : y = x := ((D1.primary i1 y).mp hy_top).trans h1
    have hnospec := (S.locEq_iff_no_ass_gen (S.le_sup_left _ _)).mp hloc1K y hy
    exact hnospec (hyx ▸ S.specializes_refl x)
  have h2eqK : D2.ideals i2 = K := by
    apply (S.ass_empty_iff_eq (S.le_sup_right (D1.ideals i1) (D2.ideals i2))).mp
    intro y hy
    have hy_top : S.Ass (D2.ideals i2) S.top y :=
      S.ass_mono_sub (S.le_sup_right _ _) (S.le_top K) hy
    have hyx : y = x := ((D2.primary i2 y).mp hy_top).trans h2
    have hnospec := (S.locEq_iff_no_ass_gen (S.le_sup_right _ _)).mp hloc2K y hy
    exact hnospec (hyx ▸ S.specializes_refl x)
  exact h1eqK.trans h2eqK.symm

private theorem main_proof :
    ∀ (S : NoetherianScheme),
      (∃ D : MinimalPrimaryDecomp S,
        ∀ U : S.Open, S.IsAffine U → IsMinimalPrimaryDecompOn S U D.ideals D.pts) ∧
      (∀ D : MinimalPrimaryDecomp S, ∀ x : S.Pt,
        (∃ i : Fin D.n, D.pts i = x) ↔ S.Ass S.bot S.top x) ∧
      (∀ (x : S.Pt), IsIsolatedAss S x →
        ∀ (D1 D2 : MinimalPrimaryDecomp S) (i1 : Fin D1.n) (i2 : Fin D2.n),
          D1.pts i1 = x → D2.pts i2 = x → D1.ideals i1 = D2.ideals i2) := fun S =>
  ⟨exists_primary_decomp S, first_uniqueness S, second_uniqueness S⟩

end OMA.S_mo_322012

theorem OMA.solution : type_of% @OMA.S_mo_322012.main :=
  OMA.S_mo_322012.main_proof
