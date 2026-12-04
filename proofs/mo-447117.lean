import OMAStatements.S_mo_447117

namespace OMA.Flags447117

open OMA.S_mo_447117
open Set Module

noncomputable section

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private abbrev K := AlgebraicClosure (ZMod 2)
private abbrev V := Fin 3 → K

private def b : Basis (Fin 3) K V := Pi.basisFun K (Fin 3)

private lemma dim_flag (i : Fin 4) : finrank K (b.flag i) = i.val := by
  let e : Fin i.val → Fin 3 := Fin.castLE (by omega)
  have hinj : Function.Injective e := Fin.castLE_injective _
  have he : b.flag i = Submodule.span K (Set.range (b ∘ e)) := by
    unfold Module.Basis.flag
    apply congrArg (Submodule.span K)
    ext v
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j.val, hj⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨e j, j.isLt, rfl⟩
  rw [he, finrank_span_eq_card (b.linearIndependent.comp _ hinj), Fintype.card_fin]

private def flag : CompleteFlag K 3 where
  sub := b.flag
  mono := b.flag_mono
  dim := dim_flag

private def v₀ : V := b 0 + b 1

private def N : Module.End K V := (b.coord 2).smulRight v₀

private lemma N_apply (x : V) : N x = b.coord 2 x • v₀ := rfl

private lemma coordB (i j : Fin 3) : b.coord i (b j) = if i = j then 1 else 0 := by
  simp [Basis.coord_apply, Finsupp.single_apply, eq_comm]

private lemma c₂v₀ : b.coord 2 v₀ = 0 := by
  simp [v₀, coordB, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

private lemma nonzero_v₀ : v₀ ≠ 0 := by
  intro h
  have he : b.coord 0 v₀ = 1 := by
    simp [v₀, coordB, show (0 : Fin 3) ≠ 1 by decide]
  rw [h, map_zero] at he
  exact zero_ne_one he

private lemma Nsq : N ^ 2 = 0 := by
  apply LinearMap.ext
  intro x
  change N (N x) = 0
  rw [N_apply, N_apply, map_smul, c₂v₀, smul_zero, zero_smul]

private lemma map_lower (i : Fin 4) (hi : i.val ≤ 2) : (flag.sub i).map N = ⊥ := by
  have hk : b.flag i ≤ LinearMap.ker (b.coord 2) := b.flag_le_ker_coord (l := 2) hi
  apply eq_bot_iff.mpr
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
  have h0 := LinearMap.mem_ker.mp (hk hx)
  change N x = 0
  simp [N_apply, h0]

private lemma map_last_rank : finrank K ((flag.sub (Fin.last 3)).map N) = 1 := by
  have htop : flag.sub (Fin.last 3) = ⊤ := b.flag_last
  rw [htop]
  have he : (⊤ : Submodule K V).map N = K ∙ v₀ := by
    apply le_antisymm
    · intro y hy
      obtain ⟨x, _, rfl⟩ := Submodule.mem_map.mp hy
      rw [N_apply]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v₀)
    · rw [Submodule.span_singleton_le_iff_mem]
      apply Submodule.mem_map.mpr
      refine ⟨b 2, by simp, ?_⟩
      simp [N_apply, coordB]
  rw [he, finrank_span_singleton nonzero_v₀]

private lemma is_fixed : Fixed N flag := by
  intro i
  by_cases h : i.val ≤ 2
  · rw [map_lower i h]
    exact bot_le
  · have he : i = Fin.last 3 := by apply Fin.ext; change i.val = 3; omega
    rw [he]
    exact le_top.trans_eq b.flag_last.symm

private def T : Tableau := [[0, 2], [1]]

private lemma T_standard : Standard T 3 := by
  simp [Standard, T, List.range_succ, List.Perm.swap]

private lemma T_attached : Attached N flag T := by
  refine ⟨T_standard, ?_⟩
  intro i k
  cases k with
  | zero =>
    have hr : RankFromTableau T i.val 0 = i.val := by
      fin_cases i <;> decide
    rw [hr, pow_zero]
    change finrank K ((flag.sub i).map LinearMap.id) = i.val
    rw [Submodule.map_id]
    exact flag.dim i
  | succ k =>
    cases k with
    | zero =>
      rw [pow_one]
      fin_cases i
      · rw [map_lower _ (by decide), finrank_bot]
        decide
      · rw [map_lower _ (by decide), finrank_bot]
        decide
      · rw [map_lower _ (by decide), finrank_bot]
        decide
      · change finrank K ((flag.sub (Fin.last 3)).map N) = RankFromTableau T 3 1
        rw [map_last_rank]
        decide
    | succ k =>
      have hpow : N ^ (k + 1 + 1) = 0 := by
        rw [show k + 1 + 1 = 2 + k by omega, pow_add, Nsq, zero_mul]
      rw [hpow, Submodule.map_zero, finrank_bot]
      fin_cases i <;> simp [RankFromTableau, T, Fin.val_natCast]

private lemma count_init (i : Fin 4) :
    (Finset.univ.filter fun k : Fin 3 => k.val < i.val).card = i.val := by
  fin_cases i <;> decide

private lemma rel_self : Relative flag flag (Equiv.refl (Fin 3)) := by
  intro i j
  change finrank K (flag.sub i ⊓ flag.sub j : Submodule K V) =
    (Finset.univ.filter fun k : Fin 3 => k.val < j.val ∧ k.val < i.val).card
  rcases le_total i j with h | h
  · have hf : (Finset.univ.filter fun k : Fin 3 => k.val < j.val ∧ k.val < i.val) =
        (Finset.univ.filter fun k : Fin 3 => k.val < i.val) := by
      ext k
      have hij : i.val ≤ j.val := h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.trans_le hij, h⟩⟩
    rw [inf_eq_left.mpr (flag.mono h), flag.dim, hf, count_init]
  · have hf : (Finset.univ.filter fun k : Fin 3 => k.val < j.val ∧ k.val < i.val) =
        (Finset.univ.filter fun k : Fin 3 => k.val < j.val) := by
      ext k
      have hji : j.val ≤ i.val := h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.1, fun h => ⟨h, h.trans_le hji⟩⟩
    rw [inf_eq_right.mpr (flag.mono h), flag.dim, hf, count_init]

private lemma not_same : RS (Equiv.refl (Fin 3)) ≠ (T, T) := by decide

end

end OMA.Flags447117

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447117.main) := by
  intro h
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  open OMA.Flags447117 in
  have h := h (ZMod 2) 3 N ⟨2, Nsq⟩ flag flag is_fixed is_fixed T T T_attached T_attached
    (Equiv.refl (Fin 3))
  exact OMA.Flags447117.not_same (h.mp OMA.Flags447117.rel_self)
