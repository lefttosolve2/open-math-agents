-- Upstream: statements/mo-373896.lean (declaration OMA.S_mo_373896.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_373896
import Mathlib

open OMA.S_mo_373896

namespace SB373896

theorem lp_of {α : Type} {l₁ l₂ : List α} (h : ListPerm l₁ l₂) : l₁.Perm l₂ := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x _ ih => exact ih.cons x
  | swap x y l => exact List.Perm.swap x y l
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem lp_to {α : Type} {l₁ l₂ : List α} (h : l₁.Perm l₂) : ListPerm l₁ l₂ := by
  induction h with
  | nil => exact ListPerm.nil
  | cons x _ ih => exact ListPerm.cons x ih
  | swap x y l => exact ListPerm.swap x y l
  | trans _ _ ih1 ih2 => exact ListPerm.trans ih1 ih2

theorem lp_iff {α : Type} {l₁ l₂ : List α} : ListPerm l₁ l₂ ↔ l₁.Perm l₂ := ⟨lp_of, lp_to⟩

theorem cnt {α : Type} [DecidableEq α] (x : α) (l : List α) : listCount x l = l.count x := by
  induction l with
  | nil => rfl
  | cons y ys ih => simp only [listCount, List.count_cons, ih, beq_iff_eq]; split_ifs <;> omega

theorem nsum (l : List Nat) : natListSum l = l.sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [natListSum, ih]

theorem key2 {α β : Type} (f : α → β) : ∀ (Ds Cs : List α) (M : List β),
    (Cs.map f).Perm (M ++ Ds.map f) →
    ∃ R K : List α, Cs.Perm (R ++ K) ∧ (R.map f).Perm M ∧ List.Forall₂ (fun a b => f a = f b) Ds K := by
  intro Ds
  induction Ds with
  | nil => intro Cs M h; exact ⟨Cs, [], by simp, by simpa using h, List.Forall₂.nil⟩
  | cons d Ds ih =>
    intro Cs M h
    have hm : f d ∈ Cs.map f := h.symm.subset (by simp)
    obtain ⟨c, hc, hcd⟩ := List.mem_map.1 hm
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hc
    have h2 : ((s ++ t).map f).Perm (M ++ Ds.map f) := by
      have e1 : ((s ++ c :: t).map f).Perm (f c :: (s ++ t).map f) := by
        simpa using (List.perm_middle (a := f c) (l₁ := s.map f) (l₂ := t.map f))
      have e2 : (M ++ (d :: Ds).map f).Perm (f d :: (M ++ Ds.map f)) := by
        simpa using (List.perm_middle (a := f d) (l₁ := M) (l₂ := Ds.map f))
      rw [hcd] at e1
      exact (e1.symm.trans (h.trans e2)).cons_inv
    obtain ⟨R, K, h1, h3, h4⟩ := ih (s ++ t) M h2
    refine ⟨R, c :: K, ?_, h3, List.Forall₂.cons hcd.symm h4⟩
    exact List.perm_middle.trans ((h1.cons c).trans List.perm_middle.symm)

variable {I : Type} [DecidableEq I]

theorem comps_list (S : PPAVSystem I) (As : List S.Obj) :
    (S.comps (ppavProdList S As)).Perm (As.map S.comps).flatten := by
  induction As with
  | nil => simp [ppavProdList, S.comps_triv]
  | cons A As ih => exact (lp_of (S.comps_prod _ _)).trans (by simpa using ih.append_left (S.comps A))

theorem irr_eq (S : PPAVSystem I) (As : List S.Obj) (h : ∀ A ∈ As, IsIrredPPAV S A) :
    As.map (fun A => (S.comps A).head?) = ((As.map S.comps).flatten).map some := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    have hA := h A (by simp)
    unfold IsIrredPPAV at hA
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hA
    simp [hx, ih (fun B hB => h B (by simp [hB]))]

theorem iso_of_head (S : PPAVSystem I) (A B : S.Obj) (hA : IsIrredPPAV S A) (hB : IsIrredPPAV S B)
    (h : (S.comps A).head? = (S.comps B).head?) : ppavIso S A B := by
  unfold IsIrredPPAV at hA hB
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hA
  obtain ⟨y, hy⟩ := List.length_eq_one_iff.1 hB
  rw [hx, hy] at h; simp at h
  unfold ppavIso; rw [hx, hy, h]; exact lp_to (List.Perm.refl _)

theorem perm_some {l₁ l₂ : List I} (h : (l₁.map some).Perm (l₂.map some)) : l₁.Perm l₂ := by
  rw [List.perm_iff_count] at h ⊢
  intro x
  have := h (some x)
  rwa [List.count_map_of_injective _ _ (Option.some_injective I),
    List.count_map_of_injective _ _ (Option.some_injective I)] at this

theorem f2_iso (S : PPAVSystem I) : ∀ (Ds K : List S.Obj), (∀ D ∈ Ds, IsIrredPPAV S D) → (∀ C ∈ K, IsIrredPPAV S C) →
    List.Forall₂ (fun a b => (S.comps a).head? = (S.comps b).head?) Ds K → List.Forall₂ (ppavIso S) Ds K := by
  intro Ds K hD hK h
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih =>
    exact List.Forall₂.cons (iso_of_head S _ _ (hD _ (by simp)) (hK _ (by simp)) hab)
      (ih (fun D hD' => hD D (by simp [hD'])) (fun C hC => hK C (by simp [hC])))

theorem core (S : PPAVSystem I) (Y : S.Obj) (Ds Cs : List S.Obj)
    (hD : ∀ D ∈ Ds, IsIrredPPAV S D) (hC : ∀ C ∈ Cs, IsIrredPPAV S C)
    (h : ppavIso S (S.prod Y (ppavProdList S Ds)) (ppavProdList S Cs)) :
    ∃ R K : List S.Obj, Cs.Perm (R ++ K) ∧ ((R.map S.comps).flatten).Perm (S.comps Y) ∧
      List.Forall₂ (ppavIso S) Ds K ∧ (∀ C ∈ R, IsIrredPPAV S C) ∧ R.length = (S.comps Y).length := by
  have h0 : (S.comps Y ++ (Ds.map S.comps).flatten).Perm (Cs.map S.comps).flatten :=
    (((comps_list S Ds).symm.append_left _).trans (lp_of (S.comps_prod _ _)).symm).trans
      ((lp_of h).trans (comps_list S Cs))
  have h1 : (Cs.map (fun A => (S.comps A).head?)).Perm
      ((S.comps Y).map some ++ Ds.map (fun A => (S.comps A).head?)) := by
    rw [irr_eq S Cs hC, irr_eq S Ds hD, ← List.map_append]; exact (h0.map some).symm
  obtain ⟨R, K, e1, e2, e3⟩ := key2 (fun A => (S.comps A).head?) Ds Cs ((S.comps Y).map some) h1
  have hR : ∀ C ∈ R, IsIrredPPAV S C := fun C hc => hC C (e1.symm.subset (by simp [hc]))
  have hK : ∀ C ∈ K, IsIrredPPAV S C := fun C hc => hC C (e1.symm.subset (by simp [hc]))
  have hl := congrArg List.length (irr_eq S R hR)
  rw [irr_eq S R hR] at e2
  have e4 := perm_some e2
  refine ⟨R, K, e1, e4, f2_iso S Ds K hD hK e3, hR, ?_⟩
  simp only [List.length_map] at hl
  rw [hl, e4.length_eq]

theorem dim_perm (S : PPAVSystem I) (A B : S.Obj) (h : ppavIso S A B) : ppavDim S A = ppavDim S B := by
  unfold ppavDim; rw [nsum, nsum]; exact ((lp_of h).map _).sum_eq

theorem part1 : Part1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α _ xs ys; rw [lp_iff, List.perm_iff_count]; simp only [cnt]
  · intro α _ xs ys zs h; exact lp_to (List.perm_append_right_iff _ |>.1 (lp_of h))
  · intro I _ S A B C h
    unfold ppavIso at *
    exact lp_to ((List.perm_append_right_iff _).1
      ((lp_of (S.comps_prod A C)).symm.trans ((lp_of h).trans (lp_of (S.comps_prod B C)))))
  · intro I _ S As Bs hA hB h
    obtain ⟨R, K, e1, -, e3, -, hl⟩ := core S S.triv As Bs hA hB (by
      unfold ppavIso
      exact lp_to ((lp_of (S.comps_prod _ _)).trans (by simpa [S.comps_triv] using lp_of h)))
    rw [S.comps_triv, List.length_nil, List.length_eq_zero_iff] at hl
    subst hl
    refine ⟨?_, K, lp_to (by simpa using e1), e3⟩
    rw [e3.length_eq, e1.length_eq]; simp

theorem part2 : Part2 := by
  refine ⟨?_, ?_⟩
  · intro I _ S Y Ds Cs hD hC h
    obtain ⟨R, K, e1, e2, e3, hR, hl⟩ := core S Y Ds Cs hD hC h
    have lC := e1.length_eq
    have lK := e3.length_eq
    simp only [List.length_append] at lC
    refine ⟨by omega, ?_, R, K, lp_to e1, by omega, e3, ?_⟩
    · intro hd
      have hne : S.comps Y ≠ [] := by
        intro h0; unfold ppavDim at hd; rw [h0] at hd; simp [natListSum] at hd
      have : 0 < (S.comps Y).length := List.length_pos_of_ne_nil hne
      omega
    · unfold ppavIso; exact lp_to ((comps_list S R).trans e2).symm
  · intro I _ S Y Ds Cs hY hD hC h
    obtain ⟨R, K, e1, e2, e3, hR, hl⟩ := core S Y Ds Cs hD hC h
    have lC := e1.length_eq
    have lK := e3.length_eq
    simp only [List.length_append] at lC
    unfold IsIrredPPAV at hY
    rw [hY] at hl
    obtain ⟨C, rfl⟩ := List.length_eq_one_iff.1 hl
    refine ⟨by simp at lC; omega, C, e1.symm.subset (by simp), ?_⟩
    unfold ppavIso; exact lp_to (by simpa using e2.symm)

theorem p3a (dims : List Nat) (h1 : ∀ g ∈ dims, 1 ≤ g) (h5 : natListSum dims = 5) :
    1 ≤ jacSingLowerBound dims := by
  rcases dims with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp [natListSum] at h5
  · simp [natListSum] at h5; subst h5; simp [jacSingLowerBound]
  · simp only [jacSingLowerBound]; omega

theorem dim_list (S : PPAVSystem I) (R : List S.Obj) :
    ppavDim S (ppavProdList S R) = natListSum (R.map (ppavDim S)) := by
  induction R with
  | nil => simp [ppavDim, ppavProdList, S.comps_triv, natListSum]
  | cons A R ih =>
    simp only [List.map_cons, natListSum]
    rw [← ih]
    have e : ppavProdList S (A :: R) = S.prod A (ppavProdList S R) := rfl
    rw [e]
    simp only [ppavDim, nsum]
    rw [((lp_of (S.comps_prod _ _)).map _).sum_eq]
    simp

theorem part3 : Part3 := by
  refine ⟨p3a, ?_, ?_⟩
  · intro dims h1 h2 h5
    rcases dims with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp at h2
    · simp at h2
    · simp only [jacSingLowerBound]; omega
  · intro I _ S Y Ds Cs singDim hD hC hdim hs hinv hlb h
    obtain ⟨R, K, e1, e2, e3, hR, hl⟩ := core S Y Ds Cs hD hC h
    have hiso : ppavIso S Y (ppavProdList S R) := lp_to ((comps_list S R).trans e2).symm
    have hsum : natListSum (R.map (ppavDim S)) = 5 := by
      rw [← hdim, dim_perm S _ _ hiso, dim_list]
    have hpos : ∀ g ∈ R.map (ppavDim S), 1 ≤ g := by
      intro g hg
      obtain ⟨C, hc, rfl⟩ := List.mem_map.1 hg
      have hC1 := hR C hc
      unfold IsIrredPPAV at hC1
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hC1
      simp only [ppavDim, hx, List.map_cons, List.map_nil, natListSum]
      have := S.compDim_pos x
      omega
    have ha := p3a _ hpos hsum
    have hb := hlb R hR
    rw [← hinv _ _ hiso, hs] at hb
    omega

theorem nrm_mul (x y : ZSqrtNeg5) : zsnNorm (zsnMul x y) = zsnNorm x * zsnNorm y := by
  simp only [zsnNorm, zsnMul]; ring

theorem nrm_nn (x : ZSqrtNeg5) : 0 ≤ zsnNorm x := by
  unfold zsnNorm; nlinarith [mul_self_nonneg x.re, mul_self_nonneg x.im]

theorem unit_iff (x : ZSqrtNeg5) : zsnIsUnit x ↔ zsnNorm x = 1 := by
  constructor
  · rintro ⟨y, hy⟩
    have h := nrm_mul x y
    rw [hy] at h
    have h1 : zsnNorm zsnOne = 1 := by simp [zsnNorm, zsnOne]
    rw [h1] at h
    exact Int.eq_one_of_mul_eq_one_right (nrm_nn x) h.symm
  · intro h
    refine ⟨⟨x.re, -x.im⟩, ?_⟩
    simp only [zsnMul, zsnOne, zsnNorm, ZSqrtNeg5.mk.injEq] at *
    constructor
    · linear_combination h
    · ring

theorem not23 (x : ZSqrtNeg5) : zsnNorm x ≠ 2 ∧ zsnNorm x ≠ 3 := by
  rcases x with ⟨a, b⟩
  simp only [zsnNorm]
  rcases eq_or_ne b 0 with h | h
  · subst h
    rcases (show a ≤ -2 ∨ (-1 ≤ a ∧ a ≤ 1) ∨ 2 ≤ a by omega) with h1 | ⟨h1, h2⟩ | h1
    · constructor <;> intro h3 <;> nlinarith
    · constructor <;> intro h3 <;> nlinarith
    · constructor <;> intro h3 <;> nlinarith
  · have : 0 < b * b := mul_self_pos.mpr h
    constructor <;> intro h3 <;> nlinarith [mul_self_nonneg a]

theorem good (N : Int) (hN : N = 4 ∨ N = 6 ∨ N = 9) (p q : Int) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p * q = N)
    (h2 : p ≠ 2) (h3 : p ≠ 3) : p = 1 ∨ q = 1 := by
  have hp0 : p ≠ 0 := by rintro rfl; omega
  have hq0 : q ≠ 0 := by rintro rfl; omega
  have hq1 : 1 ≤ q := by omega
  have hm : p * 1 ≤ p * q := mul_le_mul_of_nonneg_left hq1 hp
  have hp9 : p ≤ 9 := by omega
  have hp1 : 1 ≤ p := by omega
  interval_cases p <;> omega

theorem irr_of (x : ZSqrtNeg5) (N : Int) (hx : zsnNorm x = N) (hN : N = 4 ∨ N = 6 ∨ N = 9) :
    zsnIsIrred x := by
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := (unit_iff x).1 hu; omega
  · rw [unit_iff, unit_iff]
    have h := nrm_mul a b
    rw [hab, hx] at h
    exact good N hN _ _ (nrm_nn a) (nrm_nn b) h.symm (not23 a).1 (not23 a).2

theorem part4 : Part4 := by
  refine ⟨nrm_mul, unit_iff, not23, ?_⟩
  dsimp only
  refine ⟨?_, irr_of _ 4 (by norm_num [zsnNorm]) (by norm_num), irr_of _ 9 (by norm_num [zsnNorm]) (by norm_num),
    irr_of _ 6 (by norm_num [zsnNorm]) (by norm_num), irr_of _ 6 (by norm_num [zsnNorm]) (by norm_num), ?_, ?_⟩
  · simp only [zsnMul, ZSqrtNeg5.mk.injEq]; norm_num
  · rintro ⟨u, hu, h⟩
    have h1 := nrm_mul u ⟨2, 0⟩
    rw [h, (unit_iff u).1 hu] at h1
    norm_num [zsnNorm] at h1
  · rintro ⟨u, hu, h⟩
    have h1 := nrm_mul u ⟨2, 0⟩
    rw [h, (unit_iff u).1 hu] at h1
    norm_num [zsnNorm] at h1

end SB373896

theorem OMA.solution : type_of% @OMA.S_mo_373896.main :=
  ⟨SB373896.part1, SB373896.part2, SB373896.part3, SB373896.part4⟩
